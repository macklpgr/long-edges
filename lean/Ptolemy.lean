import Mixing

noncomputable section
namespace LongEdges

variable {V : Type} [Fintype V] {μ : Law V} {ρ C : ℝ}

def Ptolemy (d : V → V → ℝ) : Prop :=
  ∀ x y u v, d x y * d u v ≤ d x u * d y v + d x v * d y u

def mean (μ : Law V) (d : V → V → ℝ) : ℝ := μ.avg fun i => μ.avg (d i)

namespace Walk
variable (P : Walk μ) (d : V → V → ℝ)

def length : ℝ := P.edge.avg fun p => d p.1 p.2

theorem two_edges (pt : Ptolemy d) :
    P.length d ^ 2 ≤ 2 * P.edge.avg (fun p => P.pair (d p.1) (d p.2)) := by
  have h (p : V × V) : d p.1 p.2 * P.length d ≤ 2 * P.pair (d p.1) (d p.2) := by
    let k : V × V → ℝ := fun q => d p.1 q.1 * d p.2 q.2
    calc
      _ = P.edge.avg (fun q => d p.1 p.2 * d q.1 q.2) := (P.edge.scale _ _).symm
      _ ≤ P.edge.avg (fun q => k q + k q.swap) := P.edge.mono fun q => pt _ _ _ _
      _ = _ := by rw [Law.add, P.reverse k, ← two_mul]; rfl
  have m := P.edge.mono h
  rw [Law.right, Law.scale] at m
  rw [pow_two]
  exact m

/-- An estimate for the product walk proved by conditioning on its first edge. -/
theorem product (gap : P.Gap ρ) :
    P.edge.avg (fun p => P.pair (d p.1) (d p.2)) ≤
      (1-ρ) * (mean μ d)^2 + ρ * mean μ (fun i j => d i j ^ 2) := by
  let r := fun i => μ.avg (d i)
  let s := fun i => μ.avg (fun j => d i j ^ 2)
  let v := fun i => s i - (r i)^2
  have h : P.edge.avg (fun p => P.pair (d p.1) (d p.2)) ≤
      P.edge.avg (fun p => r p.1 * r p.2 + (ρ / 2) * (v p.1 + v p.2)) :=
    P.edge.mono fun _ => P.cross gap _ _
  rw [Law.add, Law.scale, Law.add, P.marginal v, P.second v] at h
  have hv : μ.avg v = μ.avg s - μ.avg (fun i => r i ^ 2) := μ.sub _ _
  rw [hv] at h
  change _ ≤ P.pair r r + _ at h
  change _ ≤ (1-ρ) * (μ.avg r)^2 + ρ * μ.avg s
  linarith only [h, (abs_le.mp (gap r)).2]

/-- This is the first inequality in the paper's Ptolemy mixing estimate. -/
theorem ptolemy_mixing (gap : P.Gap ρ) (pt : Ptolemy d) :
    P.length d ^ 2 ≤ 2 * ((1-ρ) * (mean μ d)^2 + ρ * mean μ (fun i j => d i j ^ 2)) :=
  (P.two_edges d pt).trans (mul_le_mul_of_nonneg_left (P.product d gap) (by norm_num))

theorem sharp_upper (gap : P.Gap ρ) (hρ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
    (pt : Ptolemy d) (bounds : ∀ i j, 0 ≤ d i j ∧ d i j ≤ C)
    (mass : mean μ d ≤ C / 2) :
    P.length d ^ 2 ≤ (1+ρ)*C^2/2 := by
  have m0 : 0 ≤ mean μ d := by
    rw [← μ.const 0]
    exact μ.mono fun i => (μ.const 0).symm.le.trans (μ.mono fun j => (bounds i j).1)
  have c0 : 0 ≤ C := by linarith only [m0, mass]
  have m2 : mean μ (fun i j => d i j ^ 2) ≤ C * mean μ d := by
    unfold mean
    rw [← Law.scale]
    refine μ.mono fun i => ?_
    rw [← Law.scale]
    refine μ.mono fun j => ?_
    change d i j ^ 2 ≤ C * d i j
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (bounds i j).2 (bounds i j).1
  have msq : mean μ d ^ 2 ≤ (C / 2)^2 :=
    pow_le_pow_left₀ m0 mass 2
  have h := mul_le_mul_of_nonneg_left msq (sub_nonneg.mpr h₁)
  have h' := mul_le_mul_of_nonneg_left
    (m2.trans (mul_le_mul_of_nonneg_left mass c0)) hρ
  linarith only [h, h', P.ptolemy_mixing d gap pt]

end Walk
end LongEdges

#print axioms LongEdges.Walk.two_edges
#print axioms LongEdges.Walk.product
#print axioms LongEdges.Walk.ptolemy_mixing
#print axioms LongEdges.Walk.sharp_upper
