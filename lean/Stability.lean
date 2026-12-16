import Norm

/- Endpoint variance loss and transfer of concentration to the stationary edge. -/
noncomputable section
namespace LongEdges
variable {V : Type} [Fintype V] {μ : Law V} {P : Walk μ} {ρ : ℝ}

theorem uniform_variance (T : Rows P) (d : V → V → ℝ)
    (hn : 0 ≤ ρ) (hr : ρ ≤ 1/3) (ht : T.Contraction ρ)
    (sym : ∀ i j, d i j = d j i) (diag : ∀ i, d i i = 0)
    (nn : ∀ i j, 0 ≤ d i j) (pt : Ptolemy d)
    (mass : ∀ ν : Law V, 2 * mean ν d ≤ 1) :
    P.length d ^ 2 + variance μ d ^ 2 / 9 ≤ 1/2 := by
  have hv := variance_le μ d (fun i j => ⟨nn i j,diameter sym diag mass i j⟩)
  have small : variance μ d ≤ 1/4 := by
    linarith only [hv,sq_nonneg (mean μ d-1/2)]
  have hnn : 0 ≤ variance μ d := mean.nn μ fun _ _ => sq_nonneg _
  have h := finite_variance T d hn hr ht sym diag nn pt mass
  linarith only [h, mul_nonneg (mean.nn μ nn) (sq_nonneg (1-2*mean μ d)),
    mul_nonneg (sub_nonneg.mpr hr) (mul_nonneg hnn
      (show 0 ≤ 9-variance μ d by linarith only [small]))]

theorem two_rows (P : Walk μ) (d : V → V → ℝ) (pt : Ptolemy d) (x y : V) :
    P.length d * d x y ≤
    μ.avg (fun z => d x z ^ 2) + μ.avg (fun z => d y z ^ 2) := by
  have h (p : V × V) :
      2 * d x y * d p.1 p.2 ≤
        (d x p.1 ^ 2 + d y p.1 ^ 2) + (d x p.2 ^ 2 + d y p.2 ^ 2) := by
    linarith only [pt x y p.1 p.2, sq_nonneg (d x p.1-d y p.2),
      sq_nonneg (d x p.2 - d y p.1)]
  have m := P.edge.mono h
  rw [Law.scale, Law.add, P.marginal (fun z => d x z ^ 2 + d y z ^ 2),
    P.second (fun z => d x z ^ 2 + d y z ^ 2), Law.add] at m
  unfold Walk.length
  linarith only [m]

private theorem deviation {a m : ℝ} (ha : 0 ≤ a ∧ a ≤ 1)
    (h0 : 0 ≤ m) (hm : m ≤ 1/2) :
    a^2 ≤ 1/4 + 3/2*|a-m| := by
  have h : (a+m)*(a-m) ≤ (3/2)*|a-m| :=
    (mul_le_mul_of_nonneg_left (le_abs_self (a-m)) (add_nonneg ha.1 h0)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [ha.2,hm]) (abs_nonneg _))
  linarith only [h, pow_le_pow_left₀ h0 hm 2]

/-- Only the diameter and the independent-pair mean are needed from the
mass assumption. This assertion itself uses no operator bound. -/
theorem edge_concentration (P : Walk μ) (d : V → V → ℝ) (pt : Ptolemy d)
    (bd : ∀ i j, 0 ≤ d i j ∧ d i j ≤ 1) (hm : mean μ d ≤ 1/2) :
    P.edge.avg (fun p => |P.length d * d p.1 p.2 - 1/2|) ≤
      1/2 - P.length d ^ 2 + 6 * Real.sqrt (variance μ d) := by
  let H := fun i j => |d i j - mean μ d|
  let g := fun i => μ.avg (H i)
  have h0 := mean.nn μ (fun i j => (bd i j).1)
  have cost (x : V) : μ.avg (fun z => d x z ^ 2) ≤ 1/4 + 3/2*g x := by
    have hh := μ.mono fun z => deviation (bd x z) h0 hm
    rw [Law.add,Law.const,Law.scale] at hh
    exact hh
  have h (p : V × V) : |P.length d * d p.1 p.2 - 1/2| ≤
      1/2 - P.length d * d p.1 p.2 + 3*(g p.1 + g p.2) := by
    have hp (i : V) : 0 ≤ g i := μ.nn fun _ => abs_nonneg _
    apply abs_le.mpr
    exact ⟨by linarith only [hp p.1,hp p.2],
      by linarith only [two_rows P d pt p.1 p.2,cost p.1,cost p.2]⟩
  have cs := cauchy μ H (fun _ _ => 1)
  simp only [mul_one,one_pow,mean.const] at cs
  have mg : μ.avg g ≤ Real.sqrt (variance μ d) := by
    apply Real.le_sqrt_of_sq_le
    have eq : mean μ (fun i j => H i j ^ 2) = variance μ d := by
      exact mean.congr μ fun i j => sq_abs _
    rw [eq] at cs
    exact cs
  have avg := P.edge.mono h
  rw [Law.add,Law.sub,Law.const,Law.scale,Law.scale,Law.add,P.marginal g,P.second g] at avg
  unfold Walk.length at avg ⊢
  linarith only [avg,mg]

end LongEdges

#print axioms LongEdges.uniform_variance
#print axioms LongEdges.two_rows
#print axioms LongEdges.edge_concentration
