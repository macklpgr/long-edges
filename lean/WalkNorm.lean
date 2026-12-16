import Weighted

noncomputable section
namespace LongEdges
variable {V : Type} [Fintype V]

theorem cauchy (μ : Law V) (a b : V → V → ℝ) :
    mean μ (fun i j => a i j * b i j) ^ 2 ≤
    mean μ (fun i j => a i j ^ 2) * mean μ (fun i j => b i j ^ 2) := by
  have h : 0 ≤ mean μ (fun i j => mean μ (fun k l =>
      a i j ^ 2 * b k l ^ 2 + b i j ^ 2 * a k l ^ 2 -
      2 * (a i j * b i j) * (a k l * b k l))) := by
    refine mean.nn μ fun i j => mean.nn μ fun k l => ?_
    linarith only [sq_nonneg (a i j * b k l - b i j * a k l)]
  simp only [mean.sub, mean.add, mean.scale, mean.right] at h
  linarith only [h]

namespace Rows
variable {μ : Law V} {P : Walk μ} (T : Rows P) {ρ : ℝ}

theorem square_along (ht : T.Contraction ρ) (H : V → V → ℝ) :
    mean μ (fun i j => T.along H i j ^ 2) ≤
      ρ^2 * mean μ (fun i j => H i j ^ 2) + (1-ρ^2) * rowSq μ H := by
  have h := μ.mono (fun i => ht (H i))
  rw [Law.add, Law.scale, Law.scale] at h
  exact h

theorem dot_along (gap : P.Gap ρ) (H : V → V → ℝ) :
    rowSq μ H - ρ * (mean μ (fun i j => H i j ^ 2) - rowSq μ H) ≤
      mean μ (fun i j => H i j * T.along H i j) := by
  have h (i : V) :
      (μ.avg (H i))^2 - ρ * (μ.avg (fun j => H i j ^ 2) - (μ.avg (H i))^2) ≤
      μ.avg (fun j => H i j * T.along H i j) := by
    have h' := (abs_le.mp (gap (H i))).1
    rw [T.pair_row] at h'
    unfold along
    linarith only [h']
  have h' := μ.mono h
  rw [Law.sub, Law.scale, Law.sub] at h'
  exact h'

theorem square_both (ht : T.Contraction ρ) (hr : ρ ≤ 1/3) (hn : 0 ≤ ρ)
    (d : V → V → ℝ) (sym : ∀ i j, d i j = d j i) :
    mean μ (fun i j => T.both (centered μ d) i j ^ 2) ≤
      ρ^2/9 * (variance μ d + 16 * rowSq μ (centered μ d)) := by
  let H := centered μ d
  let B := fun i j => T.along H j i
  let g := rowMean μ H
  have hsym := centered_sym μ d sym
  have hg : μ.avg g = 0 := centered_mean μ d
  have rowB (i : V) : rowMean μ B i = T.act g i := by
    unfold rowMean B along act
    rw [Law.exchange μ (T.atSite i) (fun j k => H j k)]
    refine (T.atSite i).congr fun k => μ.congr fun j => ?_
    exact hsym j k
  have gl := ht g
  rw [hg, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at gl
  have rb : rowSq μ B ≤ ρ^2 * rowSq μ H := by
    change μ.avg (fun i => rowMean μ B i ^ 2) ≤ _
    simp only [rowB]
    exact gl
  have ra : mean μ (fun i j => B i j ^ 2) ≤
      ρ^2 * variance μ d + (1-ρ^2) * rowSq μ H := by
    rw [← mean.swap]
    exact T.square_along ht H
  have hρ : ρ^2 ≤ 1/9 := by nlinarith only [hn,hr]
  have hh := T.square_along ht B
  rw [← mean.swap μ (fun i j => T.along B i j ^ 2)] at hh
  have hc : 0 ≤ variance μ d - 2 * rowSq μ H := sub_nonneg.mpr (row_control μ d sym)
  change mean μ (fun i j => T.both H i j ^ 2) ≤ _ at hh
  change mean μ (fun i j => T.both H i j ^ 2) ≤ ρ^2/9 * (variance μ d + 16 * rowSq μ H)
  linarith only [hh, mul_le_mul_of_nonneg_left ra (sq_nonneg ρ),
    mul_le_mul_of_nonneg_left rb (show 0 ≤ 1 - ρ^2 by linarith only [hρ]),
    mul_nonneg (sq_nonneg ρ) (mul_nonneg (sub_nonneg.mpr hρ) hc)]

end Rows
end LongEdges

#print axioms LongEdges.cauchy
#print axioms LongEdges.Rows.square_both
#print axioms LongEdges.Rows.dot_along
