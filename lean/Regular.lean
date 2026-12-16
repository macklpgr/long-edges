import Stability
import Mathlib.Data.Fintype.BigOperators

/- From an adjacency matrix with constant positive row sum to the oriented
   edge law, keeping the spectral assumption in unweighted coordinates. -/
noncomputable section
namespace LongEdges
open Finset

structure Regular (V : Type) [Fintype V] where
  A : V → V → ℝ
  degree : ℝ
  pos : 0 < degree
  nn : ∀ i j, 0 ≤ A i j
  sym : ∀ i j, A i j = A j i
  row : ∀ i, ∑ j, A i j = degree

namespace Regular
variable {V : Type} [Fintype V] [Nonempty V] (G : Regular V)

def uniform (V : Type) [Fintype V] [Nonempty V] : Law V where
  w _ := (Fintype.card V : ℝ)⁻¹
  pos := fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by
    have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [nsmul_eq_mul, hn]

def neighbors (i : V) : Law V where
  w j := G.A i j / G.degree
  pos := fun j => div_nonneg (G.nn _ _) G.pos.le
  total := by rw [← Finset.sum_div, G.row, div_self G.pos.ne']

def oriented : Law (V × V) where
  w p := (uniform V).w p.1 * (G.neighbors p.1).w p.2
  pos := fun p => mul_nonneg ((uniform V).pos _) ((G.neighbors _).pos _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, Law.total, mul_one]

theorem edge_avg (f : V × V → ℝ) :
    G.oriented.avg f = (uniform V).avg fun i => (G.neighbors i).avg fun j => f (i, j) := by
  simp only [Law.avg, oriented, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

def walk : Walk (uniform V) where
  edge := G.oriented
  marginal f := by
    rw [G.edge_avg]
    exact (uniform V).congr fun i => (G.neighbors i).const (f i)
  reverse f := by
    simp only [Law.avg, oriented, uniform, neighbors, Fintype.sum_prod_type, Prod.swap_prod_mk]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [G.sym j i]

def rows : Rows G.walk where
  atSite := G.neighbors
  disintegrate := G.edge_avg

def Radius (ρ : ℝ) : Prop :=
  ∀ f : V → ℝ, ∑ i, f i = 0 →
    ∑ i, (∑ j, G.A i j / G.degree * f j)^2 ≤ ρ^2 * ∑ i, f i ^ 2

theorem oriented_length (d : V → V → ℝ) :
    G.walk.length d =
      (∑ i, ∑ j, G.A i j * d i j) / ((Fintype.card V : ℝ) * G.degree) := by
  change G.oriented.avg _ = _
  rw [G.edge_avg]
  simp only [Law.avg, uniform, neighbors, ← Finset.mul_sum, div_mul_eq_mul_div,
    ← Finset.sum_div]
  ring

omit [Nonempty V] in
private theorem subtract_mean (μ : Law V) (f : V → ℝ) :
    μ.avg (fun i => (f i - μ.avg f)^2) =
      μ.avg (fun i => f i ^ 2) - (μ.avg f)^2 := by
  calc
    _ = μ.avg (fun i => f i ^ 2 - 2*μ.avg f*f i + (μ.avg f)^2) :=
      μ.congr fun _ => by ring
    _ = _ := by rw [Law.add, Law.sub, Law.scale, Law.const]; ring

theorem contraction {ρ : ℝ} (radius : G.Radius ρ) : G.rows.Contraction ρ := by
  intro f
  let μ := uniform V
  let g := fun i => f i - μ.avg f
  have hg : μ.avg g = 0 := by unfold g; rw [Law.sub,Law.const,sub_self]
  have hz : ∑ i, g i = 0 := by
    have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [μ, uniform, Law.avg, ← Finset.mul_sum] at hg
    exact (mul_eq_zero.mp hg).resolve_left (inv_ne_zero hn)
  have h : μ.avg (fun i => (G.rows.act g i)^2) ≤ ρ^2 * μ.avg (fun i => g i^2) := by
    simp only [μ, Law.avg, uniform, Rows.act, rows, neighbors, ← Finset.mul_sum]
    rw [mul_left_comm (ρ^2)]
    exact mul_le_mul_of_nonneg_left (radius g hz) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have eq : G.rows.act g = fun i => G.rows.act f i - μ.avg (G.rows.act f) := by
    rw [G.rows.stationary]
    funext i
    unfold Rows.act g
    rw [Law.sub, Law.const]
  rw [eq,subtract_mean, G.rows.stationary] at h
  unfold g at h
  rw [subtract_mean] at h
  unfold μ at h
  linarith only [h]

theorem graph_bound {ρ C : ℝ} (d : V → V → ℝ) (radius : G.Radius ρ)
    (hn : 0 ≤ ρ) (hr : ρ ≤ 1) (pt : Ptolemy d)
    (sym : ∀ i j, d i j = d j i) (diag : ∀ i, d i i = 0)
    (nn : ∀ i j, 0 ≤ d i j) (mass : ∀ ν : Law V, 2 * mean ν d ≤ C) (hc : 0 < C) :
    ((∑ i, ∑ j, G.A i j * d i j) / ((Fintype.card V : ℝ) * G.degree)) / C ≤
      Real.sqrt ((1+ρ)/2) := by
  rw [← G.oriented_length]
  exact expander_bound G.walk d (G.rows.gap_of_contraction hn (G.contraction radius))
    hn hr pt sym diag nn mass hc

theorem graph_variance {ρ : ℝ} (d : V → V → ℝ) (radius : G.Radius ρ)
    (hn : 0 ≤ ρ) (hr : ρ ≤ 1/3) (pt : Ptolemy d)
    (sym : ∀ i j, d i j = d j i) (diag : ∀ i, d i i = 0)
    (nn : ∀ i j, 0 ≤ d i j) (mass : ∀ ν : Law V, 2 * mean ν d ≤ 1) :
    ((∑ i, ∑ j, G.A i j * d i j) / ((Fintype.card V : ℝ) * G.degree))^2 +
      (1-3*ρ)*variance (uniform V) d + ρ/3 * variance (uniform V) d ^ 2 +
      mean (uniform V) d * (1-2*mean (uniform V) d)^2 ≤ 1/2 := by
  rw [← G.oriented_length]
  exact finite_variance G.rows d hn hr (G.contraction radius) sym diag nn pt mass

end Regular
end LongEdges

#print axioms LongEdges.Regular.oriented_length
#print axioms LongEdges.Regular.contraction
#print axioms LongEdges.Regular.graph_bound
#print axioms LongEdges.Regular.graph_variance
