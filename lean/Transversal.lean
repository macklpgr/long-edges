import Projections
import Averages
import Mathlib.Data.Fintype.BigOperators

/- Corollary 20. This is the deterministic estimate on an arbitrary
   transversal once the matching has been selected. -/
open Finset
noncomputable section
namespace LongEdges
open Polar

variable {V : Type} [Fintype V] [Nonempty V]

theorem law_diagonal (μ : Law V) :
    1 / (Fintype.card V : ℝ) ≤ dot μ.w μ.w := by
  let D : ℝ := Fintype.card V
  have hd : 0 < D := by unfold D; exact_mod_cast Fintype.card_pos
  have base : dot (fun _ : V => 1) μ.w = 1 := by simpa [dot] using μ.total
  have size : dot (fun _ : V => 1) (fun _ => 1) = D := by simp [dot,D]
  have p := dot_gram (fun _ : V => 1) μ.w D
  rw [base, size] at p
  apply (div_le_iff₀ hd).mpr
  apply le_of_mul_le_mul_left _ hd
  linarith only [p]

theorem frobenius_law (μ : Law V) (E : V → V → ℝ)
    (small : ∑ i, ∑ j, E i j ^ 2 ≤ 1/144) :
    mean μ E ≤ dot μ.w μ.w / 12 := by
  let x : V × V → ℝ := fun p => μ.w p.1 * μ.w p.2
  let y : V × V → ℝ := fun p => E p.1 p.2
  let S := dot μ.w μ.w
  have sp : 0 < S :=
    lt_of_lt_of_le (by exact div_pos one_pos (by exact_mod_cast Fintype.card_pos)) (law_diagonal μ)
  have hxx : dot x x = S^2 := by
    unfold S dot
    rw [Fintype.sum_prod_type, sq, Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j _ => by unfold x; ring
  have hxy : dot x y = mean μ E := by
    simp only [dot, x, y, Fintype.sum_prod_type, mean, Law.avg, Finset.mul_sum, mul_assoc]
  have hyy : dot y y ≤ 1/144 := by
    simpa only [dot,y,Fintype.sum_prod_type,sq] using small
  have q := dot_gram x y (12*S)
  rw [hxx,hxy] at q
  change mean μ E ≤ S / 12
  apply le_of_mul_le_mul_left _ sp
  linarith only [q, mul_le_mul_of_nonneg_left hyy (sq_nonneg (12*S))]

theorem transversal_energy (μ : Law V) (d : V → V → ℝ)
    (diag : ∀ i, d i i = 0)
    (small : ∑ i, ∑ j, (max (d i j ^ 2 - 1/4) 0)^2 ≤ 1/144) :
    mean μ (fun i j => d i j ^ 2) ≤ 1/4 - 1 / (6 * (Fintype.card V : ℝ)) := by
  classical
  let E := fun i j => max (d i j ^ 2 - 1/4) 0
  let D := fun i j : V => if i = j then (1:ℝ) else 0
  have di : mean μ D = dot μ.w μ.w := by
    simp [mean,Law.avg,D,dot]
  have h : mean μ (fun i j => d i j ^ 2) ≤
      mean μ (fun i j => 1/4 - 1/4 * D i j + E i j) := by
    refine mean.mono μ fun i j => ?_
    by_cases e : i = j
    · subst j
      simp [D,E,diag]
    · unfold D E
      rw [if_neg e]
      linarith only [le_max_left (d i j ^ 2 - 1/4) (0:ℝ)]
  rw [mean.add, mean.sub, mean.const, mean.scale, di] at h
  have id : 1 / (6 * (Fintype.card V : ℝ)) = 1 / (Fintype.card V : ℝ) / 6 := by ring
  rw [id]
  linarith only [h,frobenius_law μ E small,law_diagonal μ]

end LongEdges

#print axioms LongEdges.law_diagonal
#print axioms LongEdges.frobenius_law
#print axioms LongEdges.transversal_energy
