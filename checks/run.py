"""Run the exact examples and compare their output to the release transcript."""
from hashlib import sha256
from importlib.metadata import version
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
RECORD = ROOT.parent / "evidence" / "examples.txt"


def main():
    lines = []
    for dep in (ROOT / "requirements.txt").read_text().splitlines():
        name, expected = dep.strip().split("==")
        if version(name) != expected:
            raise RuntimeError("Install " + dep)
        lines.append(dep)
    for name in ["schlafli", "polar", "signs", "constants", "chains", "octahedron"]:
        source = ROOT / (name + ".py")
        lines.append("\n" + source.name + "  " + sha256(source.read_bytes()).hexdigest())
        data = subprocess.check_output([sys.executable, "-B", source.name], cwd=ROOT, text=True)
        lines.append(data.rstrip())
    transcript = "\n".join(lines) + "\n"
    print(transcript, end="")
    if not RECORD.is_file() or RECORD.read_text() != transcript:
        raise RuntimeError("The computed transcript differs from evidence/examples.txt")


if __name__ == "__main__":
    main()
