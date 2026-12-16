import Projections

/- Projection of a near-active site onto a tree innovation.
The parent and site pairings and the normalization are real input data. -/
open Finset
noncomputable section
namespace LongEdges.Polar

private theorem ratio {r t : ℝ} (ht : 0 ≤ t) (h : t ≤ r) (hr : r < 1) :
    Real.sqrt (1-t^2)*(1-r) ≤ Real.sqrt (1-r^2)*(1-t) := by
  have hr0 := ht.trans h
  have ht' := h.trans hr.le
  have hq : 0 ≤ 1-r^2 := by nlinarith only [hr0,hr]
  have hq' : 0 ≤ 1-t^2 := by nlinarith only [ht,ht']
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr ht'))
  rw [mul_pow, mul_pow, Real.sq_sqrt hq, Real.sq_sqrt hq']
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hr.le))
    (sub_nonneg.mpr h)]

theorem innovation_bound {a b z u c c₀ ε κ r : ℝ}
    (hk : 0 ≤ κ) (he : 0 ≤ ε) (hc : c₀ ≤ c) (hr : r < 1)
    (margin : κ * Real.sqrt (1-r^2) ≤ c₀*(1-r) - ε)
    (ha : c-ε ≤ |a|) (hb : |b| ≤ c) (hu : |u| ≤ r)
    (proj : z*Real.sqrt (1-u^2) = a-u*b) : κ ≤ |z| := by
  have ht := hu.trans hr.le
  have h1 : κ * Real.sqrt (1-u^2) ≤ c₀*(1-|u|) - ε := by
    have h' := ratio (abs_nonneg u) hu hr
    rw [sq_abs] at h'
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hr)
    linarith only [mul_le_mul_of_nonneg_left h' hk,
      mul_le_mul_of_nonneg_right margin (sub_nonneg.mpr ht),
      mul_nonneg he (sub_nonneg.mpr hu)]
  have h2 : |a| ≤ |z| * Real.sqrt (1-u^2) + |u| * c := by
    have h := abs_add_le (a-u*b) (u*b)
    rw [sub_add_cancel, ← proj, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (abs_nonneg u)))
  have h3 : 0 < 1-u^2 := by
    have h := mul_pos (sub_pos.mpr (hu.trans_lt hr)) (show 0 < 1+|u| by
      linarith only [abs_nonneg u])
    nlinarith only [h,sq_abs u]
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr h3)
  linarith only [h1,h2,ha,mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr ht)]

variable {E I : Type} [Fintype E] [Fintype I]

/-- Under the Gram bounds for the innovations, a proposed set of D+1
nearly active sites is impossible. I indexes these sites. A root has
edge coefficient zero. The cardinality condition uses its unattenuated
projection. No bound on graph degree is assumed. -/
theorem not_all_active (x : E → ℝ) (z : I → E → ℝ) (a b u : I → ℝ)
    (root : I) {c c₀ ε κ r δ : ℝ}
    (hx : dot x x ≤ 1) (diag : ∀ i, dot (z i) (z i) ≤ 1)
    (off : ∀ i j, i ≠ j → |dot (z i) (z j)| ≤ δ)
    (nn : 0 ≤ 1+((Fintype.card I : ℝ)-1)*δ)
    (hk : 0 ≤ κ) (he : 0 ≤ ε) (hc : c₀ ≤ c) (hec : ε ≤ c₀) (hr : r < 1)
    (margin : κ * Real.sqrt (1-r^2) ≤ c₀*(1-r) - ε)
    (count : 1+((Fintype.card I : ℝ)-1)*δ <
             (c₀-ε)^2+((Fintype.card I : ℝ)-1)*κ^2)
    (hb : ∀ i, |b i| ≤ c) (hu : ∀ i, |u i| ≤ r) (zero : u root = 0)
    (proj : ∀ i, dot (z i) x * Real.sqrt (1-u i^2) = a i - u i * b i) :
    ¬ ∀ i, c-ε ≤ |a i| := by
  classical
  intro all
  have lower (i : I) :
      κ^2 + (if i = root then (c₀-ε)^2-κ^2 else 0) ≤ dot (z i) x ^ 2 := by
    by_cases e : i = root
    · subst i
      have h := proj root
      simp [zero] at h
      have h' : c₀-ε ≤ |a root| := (sub_le_sub hc le_rfl).trans (all root)
      have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hec) h' 2
      rw [sq_abs] at hsq
      rw [if_pos rfl,h]
      linarith only [hsq]
    · have h := innovation_bound hk he hc hr margin (all i) (hb i) (hu i) (proj i)
      have hsq := pow_le_pow_left₀ hk h 2
      rw [sq_abs] at hsq
      simpa [e] using hsq
  have h := (sum_le_sum (s := univ) fun i _ => lower i).trans
    (projection_bound x z hx diag off nn)
  simp [sum_add_distrib] at h
  linarith only [h,count]

end LongEdges.Polar

#print axioms LongEdges.Polar.innovation_bound
#print axioms LongEdges.Polar.not_all_active
