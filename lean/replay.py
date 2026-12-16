#!/usr/bin/env python3
"""Rebuild the local proofs against a pinned, already built Mathlib checkout."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HOME = Path(__file__).resolve().parent
MATH = Path(os.environ["MATHLIB_ROOT"]).resolve()
ENGINE = "797c613eb9b6d4ec95db23e3e00af9ac6657f24b"
LIBRARY = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = {"LongEdges.expander_bound", "LongEdges.finite_variance", "LongEdges.sampling_bound",
           "LongEdges.Regular.graph_bound", "LongEdges.Regular.graph_variance", "LongEdges.transversal_energy",
           "LongEdges.uniform_variance", "LongEdges.edge_concentration",
           "LongEdges.Polar.not_all_active", "LongEdges.Polar.no_extensions",
           "LongEdges.Polar.future_jump", "LongEdges.Polar.speed_identity"}
LEAN = str(Path(os.environ["LEAN4_ROOT"]) / "bin" / "lean") if "LEAN4_ROOT" in os.environ else "lean"
FORBID = re.compile(r"\b(?:axiom|sorry|admit|unsafe|sorryAx|native_decide|implemented_by|extern|run_cmd|ofReduceBool)\b|skipKernelTC")
IMPORT = re.compile(r"^import\s+(\w+(?:\.\w+)*)$", re.MULTILINE)


def require(condition, reason):
    if not condition:
        raise RuntimeError(reason)


def check_repo(root, rev):
    def git(*args):
        return subprocess.check_output(["git", "--no-optional-locks", *args], cwd=root, text=True).strip()
    require(git("rev-parse", "HEAD") == rev, "Wrong commit in " + root.name)
    require(not git("status", "--porcelain", "--untracked-files=no"), "Modified dependency " + root.name)
    print(root.name, rev, flush=True)


def main():
    version = subprocess.check_output([LEAN, "--version"], cwd=HOME, text=True).strip()
    require("version 4.24.0," in version and ENGINE in version, version)
    print(version)
    check_repo(MATH, LIBRARY)
    manifest = (MATH / "lake-manifest.json").read_bytes()
    print("lake-manifest.json", sha256(manifest).hexdigest())
    roots = []
    for item in json.loads(manifest)["packages"]:
        root = MATH / ".lake" / "packages" / item["name"]
        check_repo(root, item["rev"])
        roots.append(root)
    libs = [root / ".lake/build/lib/lean" for root in [*roots, MATH]]
    files = {p.stem: p.read_bytes() for p in HOME.glob("*.lean")}
    order, seen = [], set()

    def visit(mod):
        if mod.startswith("Mathlib."):
            path = Path(*mod.split(".")).with_suffix(".olean")
            require((libs[-1] / path).is_file(), "Build or cache " + mod + " first")
            return
        if mod in order:
            return
        require(mod in files and mod not in seen, "Missing or cyclic import " + mod)
        seen.add(mod)
        source = files[mod].decode()
        require(not FORBID.search(source), "Review unsafe construct in " + mod)
        for dep in IMPORT.findall(source):
            visit(dep)
        order.append(mod)

    for module in sorted(files):
        visit(module)
    reports = set()
    with tempfile.TemporaryDirectory(prefix="longedges-") as name:
        work = Path(name)
        shutil.copyfile(HOME / "lean-toolchain", work / "lean-toolchain")
        obj = work / "objects"
        obj.mkdir()
        env = dict(os.environ, LEAN_NUM_THREADS="1",
                   LEAN_PATH=os.pathsep.join(str(p) for p in [obj, *libs]))
        for mod in order:
            data = files[mod]
            src = work / (mod + ".lean")
            src.write_bytes(data)
            out = obj / (mod + ".olean")
            require(not out.exists(), "Stale object " + mod)
            print(src.name, sha256(data).hexdigest(), flush=True)
            cmd = [LEAN, "-j", "1", "-DautoImplicit=false", "-DwarningAsError=true",
                   "-o", str(out.relative_to(work)), src.name]
            proc = subprocess.run(cmd, cwd=work, env=env, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(proc.stdout, end="", flush=True)
            require(proc.returncode == 0 and out.is_file(), "Build failed in " + mod)
            expected = re.findall(r"^#print axioms (\S+)$", data.decode(), re.MULTILINE)
            found = []
            for line in proc.stdout.splitlines():
                m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]*)\]", line)
                require(m is not None, "Unexpected output in " + mod)
                require(set(m[2].split(", ")) <= ALLOW, "Extra dependencies for " + m[1])
                found.append(m[1])
            require(found == expected and found, "Missing or unexpected report in " + mod)
            reports.update(found)
            require(src.read_bytes() == data == (HOME / src.name).read_bytes(), "Source changed: " + mod)
    require(TARGETS <= reports, "Missing main theorem")
    print(f"PASS  {len(order)} project files rebuilt, {len(reports)} distinct dependency reports.")


if __name__ == "__main__":
    main()
