import WalkNorm

/- The local-to-global mass test by sampling with replacement. -/
open Finset
noncomputable section
namespace LongEdges
variable {V : Type} [Fintype V]

namespace Sample

def row (K : V → V → ℝ) (l : List V) (x : V) := (l.map (K x)).sum

def total (K : V → V → ℝ) (l : List V) := (l.map (row K l)).sum

def prior (μ : Law V) (K : V → V → ℝ) (l : List V) := (l.map (fun i => μ.avg (K i))).sum

omit [Fintype V] in
theorem insert_cost (K : V → V → ℝ) (sym : ∀ i j, K i j = K j i)
    (diag : ∀ i, K i i = 1) (l : List V) (x : V) :
    total K (x::l) = total K l + 2*row K l x + 1 := by
  have aux (m : List V) :
      (m.map (row K (x::l))).sum = row K m x + (m.map (row K l)).sum := by
    induction m with
    | nil => simp [row]
    | cons a m ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      simp only [row,List.map_cons,List.sum_cons,sym a x]
      ring
  unfold total
  rw [List.map_cons,List.sum_cons,aux]
  have h : row K (x::l) x = 1 + row K l x := by simp [row,diag]
  rw [h]
  ring

theorem expected_row (μ : Law V) (K : V → V → ℝ)
    (sym : ∀ i j, K i j = K j i) (l : List V) :
    μ.avg (row K l) = prior μ K l := by
  induction l with
  | nil => exact μ.const 0
  | cons a l ih =>
    have aux : row K (a::l) = fun x => K a x + row K l x := by
      funext x
      simp [row,sym x a]
    rw [aux,Law.add,ih]
    simp [prior]

def expectancy (μ : Law V) (K : V → V → ℝ) (l : List V) (n : ℕ) :=
  total K l + 2*n*prior μ K l + n + n*((n:ℝ)-1)*mean μ K

theorem nonneg (μ : Law V) (K : V → V → ℝ) (sym : ∀ i j, K i j = K j i)
    (diag : ∀ i, K i i = 1) (n : ℕ) (l : List V)
    (h : ∀ m : List V, m.length = l.length+n → 0 ≤ total K m) :
    0 ≤ expectancy μ K l n := by
  induction n generalizing l with
  | zero => simpa [expectancy] using h l (by simp)
  | succ n ih =>
    have p (x : V) : 0 ≤ expectancy μ K (x::l) n :=
      ih (x::l) fun m e => h m (by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using e)
    have id : μ.avg (fun x => expectancy μ K (x::l) n) = expectancy μ K l (n+1) := by
      have aux (x : V) : prior μ K (x::l) = μ.avg (K x) + prior μ K l := by simp [prior]
      simp only [expectancy,insert_cost K sym diag,aux, Law.add, Law.scale, Law.const,
        expected_row μ K sym, Nat.cast_add, Nat.cast_one]
      unfold mean
      ring
    exact id ▸ μ.nn p

end Sample

/-- Nonnegativity is needed only on the all-ones vector of each sampled block.
Lists have length k and may repeat any of the indices. -/
theorem sampling_bound (μ : Law V) (K d : V → V → ℝ)
    (sym : ∀ i j, K i j = K j i) (diag : ∀ i, K i i = 1)
    (repr : ∀ i j, d i j ^ 2 = 2*(1-K i j))
    (k : ℕ) (hk : 2 ≤ k)
    (blocks : ∀ l : List V, l.length = k → 0 ≤ Sample.total K l) :
    mean μ d ^ 2 ≤ 2*k/((k:ℝ)-1) := by
  have h : 0 ≤ (k:ℝ) + k*((k:ℝ)-1)*mean μ K := by
    simpa [Sample.expectancy,Sample.total,Sample.prior] using
      Sample.nonneg μ K sym diag k [] (by simpa using blocks)
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have kn : 0 < (k:ℝ) := by linarith only [hk']
  have kp : 0 < (k:ℝ)-1 := by linarith only [hk']
  have h' : 0 ≤ 1 + ((k:ℝ)-1)*mean μ K :=
    nonneg_of_mul_nonneg_right (by linarith only [h] :
      0 ≤ (k:ℝ) * (1 + ((k:ℝ)-1)*mean μ K)) kn
  have cs := cauchy μ d (fun _ _ => 1)
  simp only [mul_one,one_pow,mean.const,repr,mean.scale,mean.sub] at cs
  rw [le_div_iff₀ kp]
  linarith only [h',mul_le_mul_of_nonneg_right cs kp.le]

end LongEdges

#print axioms LongEdges.Sample.nonneg
#print axioms LongEdges.sampling_bound
