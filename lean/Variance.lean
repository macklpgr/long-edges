import Averages

noncomputable section
namespace LongEdges
variable {V : Type} [Fintype V] (μ : Law V) (d : V → V → ℝ)

def centered (i j : V) := d i j - mean μ d

def variance := mean μ (fun i j => centered μ d i j ^ 2)

def rowMean (H : V → V → ℝ) (i : V) := μ.avg (H i)

def rowSq (H : V → V → ℝ) := μ.avg (fun i => rowMean μ H i ^ 2)

theorem centered_sym (sym : ∀ i j, d i j = d j i) (i j : V) :
    centered μ d i j = centered μ d j i := by unfold centered; rw [sym i j]

theorem centered_mean : mean μ (centered μ d) = 0 := by
  unfold centered
  rw [mean.sub, mean.const, sub_self]

theorem variance_id :
    variance μ d = mean μ (fun i j => d i j ^ 2) - (mean μ d)^2 := by
  calc
    _ = mean μ (fun i j => d i j ^ 2 - 2 * mean μ d * d i j + (mean μ d)^2) :=
      mean.congr μ fun i j => by unfold centered; ring
    _ = _ := by rw [mean.add, mean.sub, mean.scale, mean.const]; ring

theorem variance_le (bd : ∀ i j, 0 ≤ d i j ∧ d i j ≤ 1) :
    variance μ d ≤ mean μ d * (1 - mean μ d) := by
  have h : mean μ (fun i j => d i j ^ 2) ≤ mean μ d := by
    refine mean.mono μ fun i j => ?_
    change d i j ^ 2 ≤ d i j
    rw [sq]
    exact mul_le_of_le_one_right (bd i j).1 (bd i j).2
  rw [variance_id]
  linarith only [h]

theorem row_dot (H : V → V → ℝ) :
    mean μ (fun i j => rowMean μ H i * H i j) = rowSq μ H := by
  rw [mean.row]
  simp only [rowSq, rowMean, sq]

theorem row_control (sym : ∀ i j, d i j = d j i) :
    2 * rowSq μ (centered μ d) ≤ variance μ d := by
  let H := centered μ d
  let g := rowMean μ H
  have hg : μ.avg g = 0 := centered_mean μ d
  have hd : mean μ (fun i j => g j * H i j) = rowSq μ H := by
    rw [← mean.swap]
    exact (mean.congr μ (g := fun i j => g i * H i j) (fun i j =>
      congrArg (fun x => g i * x) (centered_sym μ d sym j i))).trans (row_dot μ H)
  have hz : 0 ≤ mean μ (fun i j => H i j ^ 2 + g i ^ 2 + g j ^ 2 +
      2 * (g i * g j) - 2 * (g i * H i j) - 2 * (g j * H i j)) := by
    refine mean.nn μ fun i j => ?_
    linarith only [sq_nonneg (H i j - g i - g j)]
  rw [mean.sub, mean.sub, mean.add, mean.add, mean.add, mean.fst, mean.snd,
      mean.scale, mean.scale, mean.scale, hd, mean.outer, hg] at hz
  have ht : mean μ (fun i j => g i * H i j) = rowSq μ H := row_dot μ H
  rw [ht] at hz
  change 0 ≤ mean μ (fun i j => H i j ^ 2) + rowSq μ H + rowSq μ H +
    2*(0*0) - 2*rowSq μ H - 2*rowSq μ H at hz
  change 2 * rowSq μ H ≤ mean μ (fun i j => H i j ^ 2)
  linarith only [hz]

theorem tilted_mass (sym : ∀ i j, d i j = d j i)
    (bd : ∀ i j, 0 ≤ d i j ∧ d i j ≤ 1) (budget : Budget μ d) (hm : mean μ d ≤ 1/2) :
    mean μ d + 2 * rowSq μ (centered μ d) ≤ 1/2 := by
  let H := centered μ d
  let g := rowMean μ H
  have hg : μ.avg g = 0 := centered_mean μ d
  have hr (i : V) : g i = μ.avg (d i) - mean μ d := by
    unfold g rowMean H centered
    rw [Law.sub, Law.const]
  have pos (i : V) : 0 ≤ 1 + 2 * g i := by
    rw [hr]
    linarith only [hm, μ.nn (f := d i) (fun j => (bd i j).1)]
  have ht := budget (fun i => 1+2*g i) pos
  rw [Law.add, Law.const, Law.scale, hg] at ht
  have hd : mean μ (fun i j => g i * d i j) = rowSq μ H := by
    rw [mean.row]
    calc
      _ = μ.avg (fun i => g i ^ 2 + mean μ d * g i) := by
        refine μ.congr fun i => ?_
        dsimp
        rw [hr i]; ring
      _ = _ := by rw [Law.add, Law.scale, hg, mul_zero, add_zero]; rfl
  have hd' : mean μ (fun i j => g j * d i j) = rowSq μ H := by
    rw [← mean.swap]
    exact (mean.congr μ (g := fun i j => g i * d i j) (fun i j =>
      congrArg (fun x => g i * x) (sym j i))).trans hd
  have hl (i j : V) : - (g i ^ 2 + g j ^ 2) ≤ 4 * (d i j - 1/2) * g i * g j := by
    linarith only [mul_nonneg (bd i j).1 (sq_nonneg (g i + g j)),
      mul_nonneg (sub_nonneg.mpr (bd i j).2) (sq_nonneg (g i - g j))]
  have h : mean μ (fun i j => d i j + 2 * (g i * d i j) + 2 * (g j * d i j) +
        2 * (g i * g j) - g i ^ 2 - g j ^ 2) ≤
        mean μ (fun i j => d i j * (1 + 2*g i) * (1 + 2*g j)) := by
    refine mean.mono μ fun i j => ?_
    linarith only [hl i j]
  rw [mean.sub, mean.sub, mean.add, mean.add, mean.add, mean.scale,
    mean.scale, mean.scale, hd, hd', mean.outer, hg, mean.fst, mean.snd] at h
  have hv : μ.avg (fun i => g i ^ 2) = rowSq μ H := rfl
  rw [hv] at h
  change mean μ d + 2 * rowSq μ H ≤ 1/2
  linarith only [ht, h]

end LongEdges

#print axioms LongEdges.variance_le
#print axioms LongEdges.row_control
#print axioms LongEdges.tilted_mass
