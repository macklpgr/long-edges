import Variance

noncomputable section
namespace LongEdges
variable {V : Type} [Fintype V] {μ : Law V} {P : Walk μ}

namespace Rows
variable (T : Rows P) (d : V → V → ℝ)

def firstTerm := mean μ (fun i j => (d i j - d i j ^ 2) * T.both d i j)

def secondTerm := mean μ (fun i j => (1 - d i j) * (T.along d i j * T.along d j i))

def edgeRow (i : V) := (T.atSite i).avg (d i)

theorem edgeRow_mean : μ.avg (T.edgeRow d) = P.length d :=
  (T.disintegrate (fun p => d p.1 p.2)).symm

/-- Condition on two independently sampled initial sites and then average over
    independent neighbors, retaining the weight 1−d of the initial sites. -/
theorem conditional (sym : ∀ i j, d i j = d j i) (pt : Ptolemy d)
    (bd : ∀ i j, d i j ≤ 1) (x z : V) :
    T.edgeRow d x * T.edgeRow d z - d x z * T.edgeRow d x * T.edgeRow d z ≤
    (d x z - d x z ^ 2) * T.both d x z +
    (1 - d x z) * (T.along d x z * T.along d z x) := by
  have h (y w : V) :
      d x y * d z w - d x z * (d x y * d z w) ≤
      (d x z - d x z ^ 2) * d y w + (1-d x z) * (d z y * d x w) := by
    rw [sym z y]
    linarith only [mul_le_mul_of_nonneg_left (pt x y z w) (sub_nonneg.mpr (bd x z))]
  have m := (T.atSite x).mono (fun y => (T.atSite z).mono (h y))
  simp only [Law.sub, Law.add, Law.scale] at m
  rw [Law.right, Law.right] at m
  unfold edgeRow both along act
  linarith only [m]

theorem weighted_ptolemy (sym : ∀ i j, d i j = d j i) (pt : Ptolemy d)
    (bd : ∀ i j, 0 ≤ d i j ∧ d i j ≤ 1) (budget : Budget μ d) :
    P.length d ^ 2 / 2 ≤ T.firstTerm d + T.secondTerm d := by
  have h := mean.mono μ (T.conditional d sym pt (fun i j => (bd i j).2))
  rw [mean.sub, mean.add, mean.outer, T.edgeRow_mean d] at h
  have k := budget (T.edgeRow d) (fun i => (T.atSite i).nn (fun j => (bd i j).1))
  rw [T.edgeRow_mean d] at k
  unfold firstTerm secondTerm
  linarith only [h, k]

end Rows
end LongEdges

#print axioms LongEdges.Rows.weighted_ptolemy
