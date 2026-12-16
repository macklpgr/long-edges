import SecondTerm

/- The finite Ptolemy variance theorem in normalized units. -/
noncomputable section
namespace LongEdges

private theorem bracket {m v s ρ : ℝ} (hn : 0 ≤ ρ) (hr : ρ ≤ 1/3)
    (hv : v ≤ m*(1-m)) (hs : 2*s ≤ v) (ht : m + 2*s ≤ 1/2) :
    (1-5*ρ/3)*v + 2*(1+7*ρ/3)*s ≤ 1/2 := by
  have hc : 0 ≤ 1-5*ρ/3 := by linarith only [hr]
  have hd : 0 ≤ 1+7*ρ/3 := by linarith only [hn]
  by_cases h : m ≤ 1/3
  · have hv' : v ≤ 2/9 := by linarith only [h, hv, sq_nonneg (m-1/3)]
    linarith only [mul_le_mul_of_nonneg_left hs hd,
      mul_le_mul_of_nonneg_left hv' hc, mul_le_mul_of_nonneg_left hv' hd,hr]
  · have hv' : v ≤ 1/4 := by linarith only [hv, sq_nonneg (m-1/2)]
    have hs' : s ≤ 1/12 := by linarith only [h,ht]
    linarith only [mul_le_mul_of_nonneg_left hv' hc, mul_le_mul_of_nonneg_left hs' hd,hn]

private theorem scalar {m v s ρ U W L : ℝ} (hn : 0 ≤ ρ) (hr : ρ ≤ 1/3)
    (hm : m ≤ 1/2) (hv : v ≤ m*(1-m)) (hs : 2*s ≤ v)
    (ht : m + 2*s ≤ 1/2)
    (hu : U ≤ m^2*(1-m) - m*v + (ρ/3)*((1-m)*(v+8*s)-v^2/2))
    (hw : W ≤ m^2*(1-m) + (1-2*m)*s + ρ*(2*m+1/3)*(v-s))
    (hL : L^2/2 ≤ U + W) :
    L^2 + (1-3*ρ)*v + ρ/3*v^2 + m*(1-2*m)^2 ≤ 1/2 := by
  have hb := bracket hn hr hv hs ht
  have hz : 0 ≤ 1-2*m := by linarith only [hm]
  linarith only [hu,hw,hL,mul_le_mul_of_nonneg_left hb hz]

variable {V : Type} [Fintype V] {μ : Law V} {P : Walk μ} {ρ : ℝ}

/-- For the stationary oriented edge law of any finite reversible chain, assume
the two-sided Rayleigh and L² contraction bounds at the same ρ. Both are the
usual consequences of an operator norm bound on the mean-zero subspace.
The mass normalization is over every law, including two-point laws. -/
theorem variance_loss (T : Rows P) (d : V → V → ℝ)
    (hn : 0 ≤ ρ) (hr : ρ ≤ 1/3) (gap : P.Gap ρ) (ht : T.Contraction ρ)
    (sym : ∀ i j, d i j = d j i) (diag : ∀ i, d i i = 0)
    (nn : ∀ i j, 0 ≤ d i j) (pt : Ptolemy d)
    (mass : ∀ ν : Law V, 2 * mean ν d ≤ 1) :
    P.length d ^ 2 + (1-3*ρ) * variance μ d + ρ/3 * variance μ d ^ 2 +
      mean μ d * (1-2*mean μ d)^2 ≤ 1/2 := by
  have bd (i j : V) := And.intro (nn i j) (diameter sym diag mass i j)
  have hm : mean μ d ≤ 1/2 := by linarith only [mass μ]
  have hb : Budget μ d := budget_of_mass mass
  exact scalar hn hr hm (variance_le μ d bd)
    (row_control μ d sym) (tilted_mass μ d sym bd hb hm)
    (T.first_bound d ht hr hn sym bd hm) (T.second_bound d ht gap hr hn sym bd)
    (T.weighted_ptolemy d sym pt bd hb)

end LongEdges

#print axioms LongEdges.variance_loss
