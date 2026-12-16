import Defect

noncomputable section
namespace LongEdges
variable {V : Type} [Fintype V] {μ : Law V} {P : Walk μ} {ρ : ℝ}

theorem Rows.gap_of_contraction (T : Rows P) (hn : 0 ≤ ρ) (ht : T.Contraction ρ) :
    P.Gap ρ := by
  intro f
  let m := μ.avg f
  let g := fun i => f i - m
  have hg : μ.avg g = 0 := by unfold g m; rw [Law.sub, Law.const, sub_self]
  have hT : μ.avg (T.act g) = 0 := (T.stationary g).trans hg
  have id : P.pair f f - m^2 = μ.avg (fun i => g i * T.act g i) := by
    have hh : P.pair f f = μ.avg (fun i =>
        g i * T.act g i + m*g i + m*T.act g i + m^2) := by
      rw [T.pair_row]
      refine μ.congr fun i => ?_
      dsimp only [g, Rows.act]
      rw [Law.sub, Law.const]
      ring
    rw [hh, Law.add, Law.add, Law.add, Law.scale, Law.scale, Law.const, hg, hT]
    ring
  have sq : μ.avg (fun i => f i ^ 2) - m^2 = μ.avg (fun i => g i ^ 2) := by
    have hh : μ.avg (fun i => g i ^ 2) =
        μ.avg (fun i => f i ^ 2 - 2*m*f i + m^2) := by
      exact μ.congr fun _ => by unfold g; ring
    rw [hh, Law.add, Law.sub, Law.scale, Law.const]
    unfold m
    ring
  have hk := ht g
  rw [hg,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hk
  have hv : 0 ≤ μ.avg (fun i => g i ^ 2) := μ.nn fun i => sq_nonneg _
  have cs := cauchy μ (fun i _ => g i) (fun i _ => T.act g i)
  simp only [mean.fst] at cs
  change |P.pair f f - m^2| ≤ ρ * (μ.avg (fun i => f i ^ 2) - m^2)
  rw [id, sq]
  have hsq := cs.trans (mul_le_mul_of_nonneg_left hk hv)
  have hpos := mul_nonneg hn hv
  refine le_of_sq_le_sq ?_ hpos
  rw [sq_abs]
  linarith only [hsq]

/-- Single operator-norm hypothesis for the finite variance-loss theorem. -/
theorem finite_variance (T : Rows P) (d : V → V → ℝ)
    (hn : 0 ≤ ρ) (hr : ρ ≤ 1/3) (ht : T.Contraction ρ)
    (sym : ∀ i j, d i j = d j i) (diag : ∀ i, d i i = 0)
    (nn : ∀ i j, 0 ≤ d i j) (pt : Ptolemy d)
    (mass : ∀ ν : Law V, 2 * mean ν d ≤ 1) :
    P.length d ^ 2 + (1-3*ρ) * variance μ d + ρ/3 * variance μ d ^ 2 +
      mean μ d * (1-2*mean μ d)^2 ≤ 1/2 :=
  variance_loss T d hn hr (T.gap_of_contraction hn ht) ht sym diag nn pt mass

end LongEdges

#print axioms LongEdges.Rows.gap_of_contraction
#print axioms LongEdges.finite_variance
