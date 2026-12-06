import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset BigOperators

namespace VerifiedLabrador

variable {R : Type*} [CommRing R]

private theorem mul_sum_local {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : R) (f : ι → R) :
    a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i := by
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih => simp only [sum_insert hx, mul_add, ih]

private theorem sum_swap {ι κ M : Type*} [DecidableEq ι] [AddCommMonoid M]
    (s : Finset ι) (t : Finset κ) (f : ι → κ → M) :
    (∑ i ∈ s, ∑ k ∈ t, f i k) = ∑ k ∈ t, ∑ i ∈ s, f i k := by
  induction s using Finset.induction with
  | empty => simp only [sum_empty, sum_const_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, ih, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by rw [sum_insert ha]

/-- Inner Ajtai commitment: `t = A z` over a commutative ring. -/
def innerCommit {m n : ℕ} (A : Fin m → Fin n → R) (z : Fin n → R) : Fin m → R :=
  fun i => ∑ j, A i j * z j

/-- Outer Ajtai commitment of the chunked inner images `t`. -/
def outerCommit {k r m : ℕ} (B : Fin k → Fin r → Fin m → R) (t : Fin r → Fin m → R) :
    Fin k → R :=
  fun u => ∑ idx, ∑ i, B u idx i * t idx i

theorem innerCommit_add {m n : ℕ} (A : Fin m → Fin n → R) (z₁ z₂ : Fin n → R) :
    innerCommit A (z₁ + z₂) = innerCommit A z₁ + innerCommit A z₂ := by
  funext i
  simp only [innerCommit, Pi.add_apply, mul_add, sum_add_distrib]

theorem innerCommit_sub {m n : ℕ} (A : Fin m → Fin n → R) (z₁ z₂ : Fin n → R) :
    innerCommit A (z₁ - z₂) = innerCommit A z₁ - innerCommit A z₂ := by
  funext i
  simp only [innerCommit, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem innerCommit_linear_comb {m n r : ℕ} (A : Fin m → Fin n → R) (c : Fin r → R)
    (Z : Fin r → Fin n → R) :
    innerCommit A (fun j => ∑ idx : Fin r, c idx * Z idx j) =
      fun i => ∑ idx : Fin r, c idx * innerCommit A (Z idx) i := by
  funext i
  simp only [innerCommit]
  have hfactor : ∀ j, A i j * ∑ idx, c idx * Z idx j = ∑ idx, c idx * (A i j * Z idx j) := by
    intro j
    rw [mul_sum_local]
    exact sum_congr rfl fun idx _ => by ring
  simp_rw [hfactor]
  rw [sum_swap (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin r))]
  refine sum_congr rfl fun idx _ => ?_
  exact (mul_sum_local Finset.univ (c idx) _).symm

theorem outerCommit_add {k r m : ℕ} (B : Fin k → Fin r → Fin m → R)
    (t₁ t₂ : Fin r → Fin m → R) :
    outerCommit B (t₁ + t₂) = outerCommit B t₁ + outerCommit B t₂ := by
  funext u
  simp only [outerCommit, Pi.add_apply, mul_add, sum_add_distrib]

theorem outerCommit_smul {k r m : ℕ} (B : Fin k → Fin r → Fin m → R) (c : R)
    (t : Fin r → Fin m → R) :
    outerCommit B (c • t) = c • outerCommit B t := by
  funext u
  have hsmul : ∀ x : R, c • x = c * x := fun _ => rfl
  simp only [outerCommit, Pi.smul_apply, hsmul]
  have hpull : ∀ idx, ∑ i, B u idx i * (c * t idx i) = c * ∑ i, B u idx i * t idx i := by
    intro idx
    simp_rw [mul_left_comm (B u idx _) c, ← mul_sum_local]
  simp_rw [hpull]
  exact (mul_sum_local Finset.univ c _).symm

theorem outerCommit_sub {k r m : ℕ} (B : Fin k → Fin r → Fin m → R)
    (t₁ t₂ : Fin r → Fin m → R) :
    outerCommit B (t₁ - t₂) = outerCommit B t₁ - outerCommit B t₂ := by
  funext u
  simp only [outerCommit, Pi.sub_apply, mul_sub, sum_sub_distrib]

/-- Same outer commitment yields a nonzero outer Module-SIS kernel vector, or equal
inner images and a nonzero inner Module-SIS kernel vector on any disagreeing chunk. -/
theorem two_tier_binding_reduction {k r m n : ℕ}
    (A : Fin m → Fin n → ℤ) (B : Fin k → Fin r → Fin m → ℤ)
    (Z1 Z2 : Fin r → Fin n → ℤ) (T1 T2 : Fin r → Fin m → ℤ)
    (hSame : outerCommit B T1 = outerCommit B T2) :
    (T1 ≠ T2 ∧ T1 - T2 ≠ 0 ∧ outerCommit B (T1 - T2) = 0) ∨
      (T1 = T2 ∧
        ∀ idx : Fin r,
          Z1 idx ≠ Z2 idx →
            innerCommit A (Z1 idx) = T1 idx →
              innerCommit A (Z2 idx) = T2 idx →
                Z1 idx - Z2 idx ≠ 0 ∧ innerCommit A (Z1 idx - Z2 idx) = 0) := by
  by_cases hT : T1 = T2
  · refine Or.inr ⟨hT, ?_⟩
    intro idx hz hIn1 hIn2
    refine ⟨?_, ?_⟩
    · intro h0
      exact hz (sub_eq_zero.mp h0)
    · rw [innerCommit_sub, hIn1, hIn2, hT, sub_self]
  · refine Or.inl ⟨hT, ?_, ?_⟩
    · intro h0
      exact hT (sub_eq_zero.mp h0)
    · rw [outerCommit_sub, hSame, sub_self]

theorem hierarchical_sis_norm_bound {n : ℕ} (z1 z2 : Fin n → ℤ) (Bz : ℤ) (j : Fin n)
    (h1 : |z1 j| ≤ Bz) (h2 : |z2 j| ≤ Bz) :
    |z1 j - z2 j| ≤ 2 * Bz := by
  have htri : |z1 j - z2 j| ≤ |z1 j| + |z2 j| := by
    rw [abs_le']
    constructor
    · linarith [le_abs_self (z1 j), neg_le_abs (z2 j)]
    · linarith [le_abs_self (z2 j), neg_le_abs (z1 j)]
  linarith [htri, add_le_add h1 h2]

end VerifiedLabrador
