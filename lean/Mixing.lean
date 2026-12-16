import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Two independent edges in a finite reversible chain. -/
open Finset
noncomputable section
namespace LongEdges

structure Law (V : Type) [Fintype V] where
  w : V → ℝ
  pos : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

variable {V : Type} [Fintype V]

namespace Law
variable (μ : Law V)

def avg (f : V → ℝ) : ℝ := ∑ i, μ.w i * f i

theorem mono {f g : V → ℝ} (h : ∀ i, f i ≤ g i) : μ.avg f ≤ μ.avg g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.pos i)

theorem add (f g : V → ℝ) :
    μ.avg (fun i => f i + g i) = μ.avg f + μ.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem sub (f g : V → ℝ) :
    μ.avg (fun i => f i - g i) = μ.avg f - μ.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem scale (c : ℝ) (f : V → ℝ) :
    μ.avg (fun i => c * f i) = c * μ.avg f := by
  simp only [avg, mul_sum, mul_left_comm c]

theorem right (f : V → ℝ) (c : ℝ) :
    μ.avg (fun i => f i * c) = μ.avg f * c := by
  simp only [avg, sum_mul, mul_assoc]

theorem const (c : ℝ) : μ.avg (fun _ => c) = c := by
  simp only [avg, ← sum_mul, μ.total, one_mul]

theorem congr {f g : V → ℝ} (h : ∀ i, f i = g i) : μ.avg f = μ.avg g :=
  congrArg μ.avg (funext h)

end Law

structure Walk (μ : Law V) where
  edge : Law (V × V)
  marginal : ∀ f : V → ℝ, edge.avg (fun p => f p.1) = μ.avg f
  reverse : ∀ f : V × V → ℝ, edge.avg (fun p => f p.swap) = edge.avg f

variable {μ : Law V} (P : Walk μ) {ρ : ℝ}

namespace Walk

theorem second (f : V → ℝ) : P.edge.avg (fun p => f p.2) = μ.avg f :=
  (P.reverse (fun p => f p.1)).trans (P.marginal f)

def pair (f g : V → ℝ) : ℝ := P.edge.avg fun p => f p.1 * g p.2

def Gap (ρ : ℝ) : Prop :=
  ∀ f : V → ℝ, |P.pair f f - (μ.avg f)^2| ≤ ρ * (μ.avg (fun i => f i ^ 2) - (μ.avg f)^2)

theorem symm (f g : V → ℝ) : P.pair g f = P.pair f g := by
  unfold pair
  rw [← P.reverse (fun p => f p.1 * g p.2)]
  exact P.edge.congr fun p => mul_comm _ _

/-- Polarization of the two-sided Rayleigh estimate. -/
theorem cross (gap : P.Gap ρ) (f g : V → ℝ) :
    P.pair f g ≤ μ.avg f * μ.avg g + (ρ / 2) *
      ((μ.avg (fun i => f i ^ 2) - (μ.avg f)^2) +
       (μ.avg (fun i => g i ^ 2) - (μ.avg g)^2)) := by
  have h₁ := (abs_le.mp (gap (fun i => f i + g i))).2
  have h₂ := (abs_le.mp (gap (fun i => f i - g i))).1
  have pair_id : P.pair (fun i => f i + g i) (fun i => f i + g i) -
      P.pair (fun i => f i - g i) (fun i => f i - g i) = 4 * P.pair f g := by
    calc
      _ = 2 * P.pair f g + 2 * P.pair g f := by
        unfold pair
        rw [← Law.sub, ← Law.scale, ← Law.scale, ← Law.add]
        exact P.edge.congr fun _ => by ring
      _ = _ := by rw [P.symm f g]; ring
  have sq_id : μ.avg (fun i => (f i + g i)^2) + μ.avg (fun i => (f i - g i)^2)
      = 2 * μ.avg (fun i => f i ^ 2) + 2 * μ.avg (fun i => g i ^ 2) := by
    rw [← Law.add, ← Law.scale, ← Law.scale, ← Law.add]
    exact μ.congr fun _ => by ring
  rw [μ.add] at h₁
  rw [μ.sub] at h₂
  linarith only [h₁, h₂, pair_id, congrArg (fun x => ρ * x) sq_id]

end Walk

end LongEdges

#print axioms LongEdges.Walk.cross
