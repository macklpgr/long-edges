import Projections

/- Euclidean and Lorentzian calculations used to localize a short geodesic. -/
open Finset
noncomputable section
namespace LongEdges.Polar

variable {E I : Type} [Fintype E]

theorem dot_sub (v x y : E → ℝ) :
    dot v (fun i => x i - y i) = dot v x - dot v y := by
  simp only [dot, mul_sub, sum_sub_distrib]

theorem offset_bound (x o : E → ℝ) {ε : ℝ}
    (hx : dot x x ≤ 1) (ho : 1-ε^2/4 ≤ dot o o) (orth : dot x o = dot o o) :
    dot (fun j => x j-o j) (fun j => x j-o j) ≤ ε^2/4 := by
  rw [dot_sub, dot_symm _ x, dot_symm _ o, dot_sub, dot_sub, dot_symm o x]
  linarith only [hx,ho,orth]

/-- An almost singular common face admits no collection of distinct extensions
exceeding the near-activity budget. Each site in I has one signed normal.
The predicate feasible includes all slabs, also those not in I. -/
theorem no_extensions (root : I) (v : I → E → ℝ) (o : E → ℝ)
    (feasible : (E → ℝ) → Prop) {ε c : ℝ} (he : 0 ≤ ε)
    (unit : ∀ i, dot (v i) (v i) ≤ 1)
    (near : 1-ε^2/4 ≤ dot o o)
    (budget : ∀ x, dot x x ≤ 1 → feasible x → ¬ ∀ i, c-ε ≤ dot (v i) x) :
    ¬ ∀ i, ∃ x, dot x x ≤ 1 ∧ feasible x ∧ dot x o = dot o o ∧ dot (v i) x = c := by
  rintro all
  obtain ⟨y,hy,fy,oy,_⟩ := all root
  have close (i : I) (x : E → ℝ) (hx : dot x x ≤ 1) (ox : dot x o = dot o o) :
      |dot (v i) x - dot (v i) o| ≤ ε/2 := by
    have h := (dot_unit (fun j => x j-o j) (v i) (unit i)).trans (offset_bound x o hx near ox)
    rw [dot_symm _ (v i),dot_sub] at h
    refine le_of_sq_le_sq ?_ (by linarith only [he])
    rw [sq_abs]
    linarith only [h]
  refine budget y hy fy fun i => ?_
  obtain ⟨x,hx,_,ox,act⟩ := all i
  linarith only [(abs_le.mp (close i x hx ox)).2, (abs_le.mp (close i y hy oy)).1, act]

/-- A nonzero causal jump is future directed when the pairing with
the hyperbolic witness is strictly negative. -/
theorem future_jump (x a b : E → ℝ) {s t : ℝ}
    (hx : dot x x ≤ 1)
    (ha : dot a a - s^2 = 1) (hb : dot b b - t^2 = 1)
    (angle : dot a b - s*t ≤ -1)
    (fa : dot a x < s) (fb : dot b x < t) :
    dot (fun i => a i + b i) (fun i => a i + b i) ≤ (s+t)^2 ∧ 0 < s+t := by
  have h (u v w : E → ℝ) :
      dot (fun i => u i + v i) w = dot u w + dot v w := by
    simp only [dot,add_mul,sum_add_distrib]
  have bound : dot (fun i => a i + b i) (fun i => a i + b i) ≤ (s+t)^2 := by
    rw [h, dot_symm a, dot_symm b (fun i => a i + b i), h, h, dot_symm b a]
    linarith only [ha,hb,angle]
  refine ⟨bound, ?_⟩
  have hc := (dot_unit (fun i => a i + b i) x hx).trans bound
  rw [h] at hc
  by_contra! neg
  have sum : dot a x + dot b x < s+t := add_lt_add fa fb
  have hh := mul_pos (sub_pos.mpr sum) (show 0 < -(s+t)-(dot a x+dot b x) by
    linarith only [neg,sum])
  linarith only [hc,hh]

/-- Cleared-denominator form of the normalized spatial speed identity.
The numerator of the derivative is (1+q²)w - q p v, with p = q'. -/
theorem speed_identity (v w : E → ℝ) {q p : ℝ}
    (hv : dot v v = 1+q^2) (hw : dot w w = 1+p^2) (cross : dot v w = q*p) :
    let a := fun i => (1+q^2)*w i-q*p*v i
    dot a a = (1+q^2)^2 + (1+q^2)*p^2 := by
  have h (u x : E → ℝ) (c : ℝ) :
      dot u (fun i => c*x i) = c*dot u x := by
    simp only [dot,mul_sum,mul_left_comm c]
  dsimp only
  rw [dot_sub,h,h,dot_symm _ w,dot_symm _ v,dot_sub,dot_sub,h,h,h,h,
    dot_symm w v,hv,hw,cross]
  ring

end LongEdges.Polar

#print axioms LongEdges.Polar.no_extensions
#print axioms LongEdges.Polar.future_jump
#print axioms LongEdges.Polar.speed_identity
