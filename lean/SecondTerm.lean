import FirstTerm

noncomputable section
namespace LongEdges.Rows
variable {V : Type} [Fintype V] {μ : Law V} {P : Walk μ}
variable (T : Rows P) {ρ : ℝ} (d : V → V → ℝ)

private theorem product_bound (m a b u : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) :
    (1-u) * ((a+m)*(b+m)) ≤ m^2 * (1-u) +
      (m*(1-m)*a - m*((u-m)*a) + (1/2)*a^2) +
      (m*(1-m)*b - m*((u-m)*b) + (1/2)*b^2) := by
  linarith only [mul_nonneg (sub_nonneg.mpr hu.2) (sq_nonneg (a-b)),
    mul_nonneg hu.1 (sq_nonneg a), mul_nonneg hu.1 (sq_nonneg b)]

theorem second_bound (ht : T.Contraction ρ) (gap : P.Gap ρ) (hr : ρ ≤ 1/3)
    (hn : 0 ≤ ρ) (sym : ∀ i j, d i j = d j i) (bd : ∀ i j, 0 ≤ d i j ∧ d i j ≤ 1) :
    T.secondTerm d ≤ (mean μ d)^2 * (1-mean μ d) +
       (1 - 2 * mean μ d) * rowSq μ (centered μ d) +
       ρ * (2 * mean μ d + 1/3) * (variance μ d - rowSq μ (centered μ d)) := by
  let m := mean μ d
  let H := centered μ d
  let A := T.along H
  let B := fun i j => m*(1-m)*A i j - m*(H i j*A i j) + (1/2)*A i j ^ 2
  have ha (i j : V) : T.along d i j = A i j + m := by
    unfold A H along act centered m
    rw [Law.sub, Law.const, sub_add_cancel]
  have hA : mean μ A = 0 := (T.mean_along H).trans (centered_mean μ d)
  have id : mean μ B = -m * mean μ (fun i j => H i j * A i j) +
      (1/2)*mean μ (fun i j => A i j ^ 2) := by
    unfold B
    rw [mean.add, mean.sub, mean.scale, mean.scale, mean.scale, hA]
    ring
  have hk : T.secondTerm d ≤
      mean μ (fun i j => m^2 * (1-d i j) + B i j + B j i) := by
    refine mean.mono μ fun i j => ?_
    dsimp only [B,H,centered]
    rw [ha i j, ha j i, sym j i]
    exact product_bound m (A i j) (A j i) _ (bd i j)
  rw [mean.add, mean.add, mean.swap μ B, mean.scale, mean.sub, mean.const, id] at hk
  have h1 := T.dot_along gap H
  have h2 := T.square_along ht H
  change rowSq μ H - ρ * (variance μ d - rowSq μ H) ≤
      mean μ (fun i j => H i j * A i j) at h1
  change mean μ (fun i j => A i j ^ 2) ≤ ρ^2 * variance μ d + (1-ρ^2) * rowSq μ H at h2
  have hv : 0 ≤ variance μ d - rowSq μ H := by
    have hs : 0 ≤ rowSq μ H := μ.nn fun i => sq_nonneg _
    have hc : 2 * rowSq μ H ≤ variance μ d := row_control μ d sym
    linarith only [hc, hs]
  have hm : 0 ≤ m := mean.nn μ fun i j => (bd i j).1
  have hh : 0 ≤ ρ/3 - ρ^2 := by nlinarith only [hr, hn]
  change T.secondTerm d ≤ m^2 * (1-m) + (1-2*m)*rowSq μ H +
    ρ * (2*m+1/3)*(variance μ d - rowSq μ H)
  change T.secondTerm d ≤ m^2 * (1-m) + _ + _ at hk
  linarith only [hk, mul_le_mul_of_nonneg_left h1 hm, h2, mul_nonneg hh hv]

end LongEdges.Rows

#print axioms LongEdges.Rows.second_bound
