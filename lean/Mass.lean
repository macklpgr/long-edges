import Ptolemy

noncomputable section
namespace LongEdges
open Finset
variable {V : Type} [Fintype V]

def pairLaw [DecidableEq V] (i j : V) : Law V where
  w k := (if k = i then 1/2 else 0) + (if k = j then 1/2 else 0)
  pos := by intro k; split_ifs <;> norm_num
  total := by rw [sum_add_distrib]; simp; norm_num

theorem pairLaw_avg [DecidableEq V] (i j : V) (f : V → ℝ) :
    (pairLaw i j).avg f = (f i + f j)/2 := by
  simp [Law.avg, pairLaw, add_mul, ite_mul, sum_add_distrib]
  ring

/-- The all-law bound in the denominator implies the bound on individual pairs. -/
theorem diameter {C : ℝ} {d : V → V → ℝ}
    (sym : ∀ i j, d i j = d j i) (diag : ∀ i, d i i = 0)
    (mass : ∀ ν : Law V, 2 * mean ν d ≤ C) (i j : V) : d i j ≤ C := by
  classical
  have h := mass (pairLaw i j)
  simp only [mean, pairLaw_avg, diag, sym j i] at h
  linarith only [h]

theorem expander_bound {μ : Law V} (P : Walk μ) (d : V → V → ℝ)
    {ρ C : ℝ} (gap : P.Gap ρ) (hρ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
    (pt : Ptolemy d) (sym : ∀ i j, d i j = d j i)
    (diag : ∀ i, d i i = 0) (nn : ∀ i j, 0 ≤ d i j)
    (mass : ∀ ν : Law V, 2 * mean ν d ≤ C) (hc : 0 < C) :
    P.length d / C ≤ Real.sqrt ((1+ρ)/2) := by
  have h := P.sharp_upper d gap hρ h₁ pt
    (fun i j => ⟨nn i j, diameter sym diag mass i j⟩) (by linarith only [mass μ])
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, div_le_iff₀ (pow_pos hc 2)]
  linarith only [h]

end LongEdges

#print axioms LongEdges.diameter
#print axioms LongEdges.expander_bound
