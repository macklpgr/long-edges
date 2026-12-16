import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- A dimension-free projection bound in coordinates. -/
open Finset
noncomputable section
namespace LongEdges.Polar

variable {E I : Type} [Fintype E] [Fintype I]

def dot (x y : E → ℝ) : ℝ := ∑ i, x i * y i

theorem dot_symm (x y : E → ℝ) : dot x y = dot y x := by
  unfold dot
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem dot_pos (x : E → ℝ) : 0 ≤ dot x x :=
  sum_nonneg fun _ _ => mul_self_nonneg _

theorem dot_gram (x y : E → ℝ) (c : ℝ) :
    0 ≤ dot x x - 2*c*dot x y + c^2*dot y y := by
  have h : 0 ≤ ∑ i, (x i*x i - 2*c*(x i*y i)+c^2*(y i*y i)) := by
    exact sum_nonneg fun i _ => by linarith only [sq_nonneg (x i - c*y i)]
  unfold dot
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at h
  exact h

theorem dot_unit (x y : E → ℝ) (hy : dot y y ≤ 1) : dot x y ^ 2 ≤ dot x x := by
  linarith only [dot_gram x y (dot x y), mul_le_mul_of_nonneg_left hy (sq_nonneg (dot x y))]

def combine (a : I → ℝ) (z : I → E → ℝ) (j : E) : ℝ := ∑ i, a i * z i j

theorem dot_combine (a : I → ℝ) (z : I → E → ℝ) (x : E → ℝ) :
    dot (combine a z) x = ∑ i, a i * dot (z i) x := by
  simp only [dot, combine, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

private theorem cross_term {a b c δ : ℝ} (h : |c| ≤ δ) :
    a*b*c ≤ δ*(a^2+b^2)/2 := by
  have hp := mul_nonneg (sub_nonneg.mpr (abs_le.mp h).2) (sq_nonneg (a+b))
  have hm := mul_nonneg (sub_nonneg.mpr (abs_le.mp h).1) (sq_nonneg (a-b))
  linarith only [hp,hm]

theorem gram_bound (a : I → ℝ) (z : I → E → ℝ) {δ : ℝ}
    (diag : ∀ i, dot (z i) (z i) ≤ 1)
    (off : ∀ i j, i ≠ j → |dot (z i) (z j)| ≤ δ) :
    dot (combine a z) (combine a z) ≤
      (1+((Fintype.card I : ℝ)-1)*δ) * ∑ i, a i ^ 2 := by
  classical
  have h (i j : I) : a i * (a j * dot (z i) (z j)) ≤
      (if i = j then (1-δ)*a i^2 else 0) + δ/2*a i^2 + δ/2*a j^2 := by
    by_cases e : i = j
    · subst j
      rw [if_pos rfl]
      linarith only [mul_le_mul_of_nonneg_left (diag i) (sq_nonneg (a i))]
    · rw [if_neg e]
      linarith only [cross_term (a := a i) (b := a j) (off i j e)]
  rw [dot_combine]
  calc
    _ = ∑ i, ∑ j, a i * (a j * dot (z i) (z j)) := by
      refine sum_congr rfl fun i _ => ?_
      rw [dot_symm, dot_combine, mul_sum]
      exact sum_congr rfl fun j _ => by rw [dot_symm (z j)]
    _ ≤ ∑ i, ∑ j, ((if i = j then (1-δ)*a i^2 else 0) + δ/2*a i^2 + δ/2*a j^2) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
    _ = _ := by
      simp [sum_add_distrib, ← mul_sum]
      ring

/-- The estimate applied to the selected innovations, including the distinguished root. -/
theorem projection_bound (x : E → ℝ) (z : I → E → ℝ) {δ : ℝ}
    (hx : dot x x ≤ 1) (diag : ∀ i, dot (z i) (z i) ≤ 1)
    (off : ∀ i j, i ≠ j → |dot (z i) (z j)| ≤ δ)
    (nn : 0 ≤ 1 + ((Fintype.card I : ℝ)-1)*δ) :
    (∑ i, dot (z i) x ^ 2) ≤ 1 + ((Fintype.card I : ℝ)-1)*δ := by
  let a := fun i => dot (z i) x
  have p : dot (combine a z) x = ∑ i, a i ^ 2 := by
    rw [dot_combine]
    exact sum_congr rfl fun _ _ => by rw [pow_two]
  have h := (dot_unit (combine a z) x hx).trans (gram_bound a z diag off)
  rw [p] at h
  by_contra! e
  have pos : 0 < ∑ i, a i ^ 2 := nn.trans_lt e
  exact (not_lt_of_ge h) (by rw [pow_two]; exact mul_lt_mul_of_pos_right e pos)

end LongEdges.Polar

#print axioms LongEdges.Polar.dot_unit
#print axioms LongEdges.Polar.projection_bound
