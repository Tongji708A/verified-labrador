import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic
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

private theorem int_nsmul_eq_mul (n : ℕ) (a : ℤ) : n • a = (n : ℤ) * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ih, Nat.cast_succ]
    ring

private theorem abs_sum_le_sum_abs {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) :
    |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := by
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    simp only [sum_insert hx]
    exact (abs_add_le (f x) (∑ i ∈ s, f i)).trans (add_le_add le_rfl ih)

/-- Johnson–Lindenstrauss projection `«Π» z`, one row-dot per output coordinate. -/
def jlProject {k n : ℕ} («Π» : Fin k → Fin n → R) (z : Fin n → R) : Fin k → R :=
  fun i => ∑ j, «Π» i j * z j

theorem jlProject_add {k n : ℕ} («Π» : Fin k → Fin n → R) (z₁ z₂ : Fin n → R) :
    jlProject «Π» (z₁ + z₂) = jlProject «Π» z₁ + jlProject «Π» z₂ := by
  funext i
  simp only [jlProject, Pi.add_apply, mul_add, sum_add_distrib]

theorem jlProject_smul {k n : ℕ} («Π» : Fin k → Fin n → R) (c : R) (z : Fin n → R) :
    jlProject «Π» (c • z) = c • jlProject «Π» z := by
  funext i
  have hc : ∀ x : R, c • x = c * x := fun _ => rfl
  simp only [jlProject, Pi.smul_apply, hc]
  simp_rw [mul_left_comm («Π» i _) c, ← mul_sum_local]

/-- Sign-symmetric pairs cancel the cross term, so `ℓ₂²` is unbiased in expectation. -/
theorem antipodal_cross_cancel (u v : R) :
    (u + v) ^ 2 + (u - v) ^ 2 = 2 * (u ^ 2 + v ^ 2) := by
  ring

/-- Two-coordinate Rademacher / antipodal identity: both sign patterns on the second coordinate. -/
theorem rademacher_two_coord_iso (z0 z1 : R) :
    ((1 * z0 + 1 * z1) ^ 2 + (1 * z0 + (-1) * z1) ^ 2) = 2 * (z0 ^ 2 + z1 ^ 2) := by
  ring

/-- Four antipodal patterns on the last two coordinates of a 3-vector. -/
theorem rademacher_three_coord_iso (z0 z1 z2 : R) :
    ((z0 + z1 + z2) ^ 2 + (z0 + z1 + (-1) * z2) ^ 2 +
        (z0 + (-1) * z1 + z2) ^ 2 + (z0 + (-1) * z1 + (-1) * z2) ^ 2) =
      4 * (z0 ^ 2 + z1 ^ 2 + z2 ^ 2) := by
  ring

theorem jlProject_row_linf_bound {k n : ℕ} («Π» : Fin k → Fin n → ℤ) (z : Fin n → ℤ) (B : ℤ)
    (hB : 0 ≤ B) (hPi : ∀ i j, |«Π» i j| ≤ 1) (hz : ∀ j, |z j| ≤ B) (i : Fin k) :
    |jlProject «Π» z i| ≤ (n : ℤ) * B := by
  have hentry : ∀ j : Fin n, |«Π» i j * z j| ≤ B := by
    intro j
    have habs : -1 ≤ «Π» i j ∧ «Π» i j ≤ 1 := abs_le.mp (hPi i j)
    have htri : «Π» i j = -1 ∨ «Π» i j = 0 ∨ «Π» i j = 1 := by omega
    rcases htri with h | h | h
    · rw [h, neg_one_mul, abs_neg]; exact hz j
    · rw [h, zero_mul, abs_zero]; exact hB
    · rw [h, one_mul]; exact hz j
  calc
    |jlProject «Π» z i| = |∑ j, «Π» i j * z j| := rfl
    _ ≤ ∑ j, |«Π» i j * z j| := abs_sum_le_sum_abs univ _
    _ ≤ ∑ j : Fin n, B := sum_le_sum fun j _ => hentry j
    _ = (n : ℤ) * B := by
      rw [sum_const, card_univ, Fintype.card_fin, int_nsmul_eq_mul]

theorem jl_projected_norm_sq_nonneg {k n : ℕ} («Π» : Fin k → Fin n → ℤ) (z : Fin n → ℤ) :
    0 ≤ ∑ i : Fin k, (jlProject «Π» z i) ^ 2 :=
  sum_nonneg fun _ _ => sq_nonneg _

end VerifiedLabrador
