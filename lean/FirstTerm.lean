import WalkNorm

noncomputable section
namespace LongEdges
variable {V : Type} [Fintype V] {μ : Law V} {P : Walk μ}
namespace Rows
variable (T : Rows P) {ρ : ℝ} (d : V → V → ℝ)

private theorem fluctuation (m u : ℝ) (hm : m ≤ 1/2) (hu : 0 ≤ u ∧ u ≤ 1) :
    (u - u^2 - (m-m^2))^2 ≤ (1-m)^2 * (u-m)^2 := by
  have id : u-u^2-(m-m^2) = (1-u-m)*(u-m) := by ring
  rw [id, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (show (1-u-m)^2 ≤ (1-m)^2 by
      linarith only [mul_nonneg hu.1 (show 0 ≤ 2-u-2*m by linarith only [hu.2,hm])])
    (sq_nonneg _)

private theorem square_step {v s m q : ℝ} (hv : 0 ≤ v) (hs : 0 ≤ s)
    (hm : m ≤ 1/2) (hm0 : 0 ≤ m) (hr : 0 ≤ ρ)
    (hv1 : v ≤ m*(1-m))
    (hq : q^2 ≤ ((1-m)^2 * v - v^2) * (ρ^2/9 * (v + 16*s))) :
    q ≤ ρ/3 * ((1-m)*(v+8*s) - v^2/2) := by
  have hn : 0 ≤ (1-m)*(v+8*s)-v^2/2 := by
    have h1 : v ≤ 1/4 := by linarith only [hv1,sq_nonneg (m-1/2)]
    linarith only [mul_nonneg hv (show 0 ≤ 1-m-v/2 by linarith only [hm,h1]),
      mul_nonneg hs (show 0 ≤ 1-m by linarith only [hm])]
  have bound : ((1-m)^2*v-v^2)*(v+16*s) ≤ ((1-m)*(v+8*s)-v^2/2)^2 := by
    linarith only [sq_nonneg ((1-m)*s),sq_nonneg (v^2),
      mul_nonneg (sq_nonneg v) (mul_nonneg hm0 hv),
      mul_nonneg (sq_nonneg v) (mul_nonneg (show 0 ≤ 1+m by linarith only [hm0]) hs)]
  refine le_of_sq_le_sq ?_ (mul_nonneg (by linarith only [hr]) hn)
  linarith only [hq,mul_le_mul_of_nonneg_left bound (sq_nonneg ρ)]

theorem first_bound (ht : T.Contraction ρ) (hr : ρ ≤ 1/3) (hn : 0 ≤ ρ)
    (sym : ∀ i j, d i j = d j i) (bd : ∀ i j, 0 ≤ d i j ∧ d i j ≤ 1)
    (hm : mean μ d ≤ 1/2) :
    T.firstTerm d ≤ (mean μ d)^2 * (1-mean μ d) - mean μ d * variance μ d +
      (ρ/3) * ((1-mean μ d)*(variance μ d + 8 * rowSq μ (centered μ d)) -
        variance μ d ^ 2 / 2) := by
  let m := mean μ d
  let A := fun i j => d i j - d i j ^ 2
  let B := fun i j => A i j - (m-m^2)
  let Q := T.both (centered μ d)
  have hA : mean μ A = m - m^2 - variance μ d := by
    unfold A m
    rw [mean.sub, variance_id]; ring
  have hQ : mean μ Q = 0 := (T.mean_both _).trans (centered_mean μ d)
  have hq (i j : V) : Q i j = T.both d i j - m := by
    unfold Q both along act centered m
    simp only [Law.sub, Law.const]
  have b2 : mean μ (fun i j => B i j ^ 2) ≤ (1-m)^2 * variance μ d := by
    unfold variance
    rw [← mean.scale]
    exact mean.mono μ fun i j => fluctuation m (d i j) hm (bd i j)
  have hv : 0 ≤ variance μ d := mean.nn μ fun i j => sq_nonneg _
  have hs : 0 ≤ rowSq μ (centered μ d) := μ.nn fun i => sq_nonneg _
  have sqB := T.square_both ht hr hn d sym
  have avB : mean μ B = -variance μ d := by
    unfold B
    rw [mean.sub,mean.const,hA]
    ring
  have bc : variance μ B ≤ (1-m)^2 * variance μ d - variance μ d ^ 2 := by
    rw [variance_id,avB,neg_sq]
    exact sub_le_sub b2 le_rfl
  have bc0 : 0 ≤ variance μ B := mean.nn μ fun _ _ => sq_nonneg _
  have hm0 : 0 ≤ mean μ d := mean.nn μ fun i j => (bd i j).1
  have qq : mean μ (fun i j => B i j * Q i j) ≤
      ρ/3 * ((1-m)*(variance μ d + 8 * rowSq μ (centered μ d)) -
        variance μ d ^ 2/2) := by
    apply square_step hv hs hm hm0 hn (variance_le μ d bd)
    have cs := cauchy μ (centered μ B) Q
    have eq : mean μ (fun i j => centered μ B i j * Q i j) =
        mean μ (fun i j => B i j * Q i j) := by
      simp only [centered,sub_mul,mean.sub,mean.scale,hQ,mul_zero,sub_zero]
    rw [eq] at cs
    exact cs.trans (mul_le_mul bc sqB (mean.nn μ fun _ _ => sq_nonneg _) (bc0.trans bc))
  have id : T.firstTerm d = m * mean μ A + (m-m^2) * mean μ Q +
      mean μ (fun i j => B i j * Q i j) := by
    rw [← mean.scale, ← mean.scale, ← mean.add, ← mean.add]
    unfold firstTerm
    refine mean.congr μ fun i j => ?_
    dsimp only [B,A]
    rw [hq]
    ring
  rw [id, hQ, hA]
  change _ ≤ m ^ 2 * (1-m) - m * variance μ d +
    ρ/3 * ((1-m)*(variance μ d + 8 * rowSq μ (centered μ d)) - variance μ d ^ 2/2)
  linarith only [qq]

end Rows
end LongEdges

#print axioms LongEdges.Rows.first_bound
