import Mass
import Mathlib.Tactic.FieldSimp

/- Algebra of finite expectations, stationary rows, and a homogeneous mass test. -/
open Finset
noncomputable section
namespace LongEdges
variable {V : Type} [Fintype V]
namespace Law
variable (μ : Law V)

theorem nn {f : V → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ μ.avg f :=
  (μ.const 0).symm.le.trans (μ.mono h)

theorem exchange {U : Type} [Fintype U] (ν : Law U) (f : V → U → ℝ) :
    μ.avg (fun i => ν.avg (f i)) = ν.avg (fun j => μ.avg (fun i => f i j)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

end Law

namespace mean
variable (μ : Law V)

theorem congr {f g : V → V → ℝ} (h : ∀ i j, f i j = g i j) :
    mean μ f = mean μ g := congrArg (mean μ) (funext fun i => funext (h i))

theorem swap (f : V → V → ℝ) :
    mean μ (fun i j => f j i) = mean μ f := (μ.exchange μ f).symm

theorem mono {f g : V → V → ℝ} (h : ∀ i j, f i j ≤ g i j) :
    mean μ f ≤ mean μ g := μ.mono fun i => μ.mono (h i)

theorem nn {f : V → V → ℝ} (h : ∀ i j, 0 ≤ f i j) : 0 ≤ mean μ f :=
  μ.nn fun i => μ.nn (h i)

theorem add (f g : V → V → ℝ) :
    mean μ (fun i j => f i j + g i j) = mean μ f + mean μ g := by
  simp only [mean, Law.add]

theorem sub (f g : V → V → ℝ) :
    mean μ (fun i j => f i j - g i j) = mean μ f - mean μ g := by
  simp only [mean, Law.sub]

theorem scale (c : ℝ) (f : V → V → ℝ) :
    mean μ (fun i j => c * f i j) = c * mean μ f := by
  simp only [mean, Law.scale]

theorem right (f : V → V → ℝ) (c : ℝ) :
    mean μ (fun i j => f i j * c) = mean μ f * c := by
  simp only [mean, Law.right]

theorem const (c : ℝ) : mean μ (fun _ _ => c) = c := by
  simp only [mean, Law.const]

theorem fst (f : V → ℝ) : mean μ (fun i _ => f i) = μ.avg f := by
  simp only [mean, Law.const]

theorem snd (f : V → ℝ) : mean μ (fun _ j => f j) = μ.avg f :=
  μ.const _

theorem outer (f g : V → ℝ) :
    mean μ (fun i j => f i * g j) = μ.avg f * μ.avg g := by
  simp only [mean, Law.scale, Law.right]

theorem row (f : V → ℝ) (g : V → V → ℝ) :
    mean μ (fun i j => f i * g i j) = μ.avg (fun i => f i * μ.avg (g i)) := by
  simp only [mean, Law.scale]

end mean

variable {μ : Law V}

/-- Conditional rows of the oriented edge law, written separately so that null
    stationary weights are harmless. -/
structure Rows (P : Walk μ) where
  atSite : V → Law V
  disintegrate : ∀ f : V × V → ℝ,
    P.edge.avg f = μ.avg fun x => (atSite x).avg fun y => f (x, y)

namespace Rows
variable {P : Walk μ} (T : Rows P)

def act (f : V → ℝ) (x : V) := (T.atSite x).avg f

def along (H : V → V → ℝ) (x z : V) := T.act (H x) z

def both (H : V → V → ℝ) (x z : V) :=
  (T.atSite x).avg (fun y => T.along H y z)

theorem stationary (f : V → ℝ) : μ.avg (T.act f) = μ.avg f :=
  (T.disintegrate (fun p => f p.2)).symm.trans (P.second f)

theorem mean_along (f : V → V → ℝ) : mean μ (T.along f) = mean μ f := by
  unfold mean
  exact μ.congr fun i => T.stationary (f i)

theorem mean_both (f : V → V → ℝ) : mean μ (T.both f) = mean μ f := by
  rw [← T.mean_along f, ← mean.swap μ (T.both f), ← mean.swap μ (T.along f)]
  exact μ.congr fun j => T.stationary (fun i => T.along f i j)

theorem pair_row (f g : V → ℝ) : P.pair f g = μ.avg (fun i => f i * T.act g i) := by
  unfold Walk.pair act
  rw [T.disintegrate]
  exact μ.congr fun i => (T.atSite i).scale (f i) g

/-- Squared operator norm on functions orthogonal to constants. -/
def Contraction (ρ : ℝ) : Prop :=
  ∀ f : V → ℝ, μ.avg (fun i => (T.act f i)^2) ≤
    ρ^2 * μ.avg (fun i => f i ^ 2) + (1-ρ^2) * (μ.avg f)^2

end Rows

/-- Homogeneous version, sufficient for testing nonnegative densities. -/
def Budget (μ : Law V) (d : V → V → ℝ) : Prop :=
  ∀ f : V → ℝ, (∀ i, 0 ≤ f i) →
    2 * mean μ (fun i j => d i j * f i * f j) ≤ (μ.avg f)^2

theorem budget_of_mass {d : V → V → ℝ} (mass : ∀ ν : Law V, 2 * mean ν d ≤ 1) :
    Budget μ d := by
  intro f h
  by_cases he : μ.avg f = 0
  · have hw : ∀ i, μ.w i * f i = 0 := fun i =>
      (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun j => μ.w j * f j)
        (fun j _ => mul_nonneg (μ.pos j) (h j))).mp he i (mem_univ i)
    have hz : mean μ (fun i j => d i j * f i * f j) = 0 := by
      unfold mean Law.avg
      refine sum_eq_zero fun i _ => ?_
      rw [mul_sum]
      refine sum_eq_zero fun j _ => ?_
      rw [show μ.w i * (μ.w j * (d i j * f i * f j)) =
            μ.w i * f i * (μ.w j * d i j * f j) by ring, hw i, zero_mul]
    rw [hz, he]; norm_num
  let ν : Law V := ⟨fun i => μ.w i * f i / μ.avg f,
    fun i => div_nonneg (mul_nonneg (μ.pos i) (h i)) (μ.nn h),
    by rw [← sum_div]; exact div_self he⟩
  have hd : mean μ (fun i j => d i j * f i * f j) = (μ.avg f)^2 * mean ν d := by
    simp only [mean, Law.avg, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    change μ.w i * (μ.w j * (d i j * f i * f j)) =
      (μ.avg f)^2 * (μ.w i * f i / μ.avg f * (μ.w j * f j / μ.avg f * d i j))
    field_simp
  rw [hd]
  linarith only [mul_le_mul_of_nonneg_left (mass ν) (sq_nonneg (μ.avg f))]

end LongEdges

#print axioms LongEdges.budget_of_mass
#print axioms LongEdges.Rows.mean_both
