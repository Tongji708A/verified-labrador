import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

open Finset BigOperators

namespace VerifiedLabrador

variable {R : Type*} [CommRing R]

/-- Symmetric inner product used to aggregate LaBRADOR garbage polynomials.
Pairwise garbage entries are `G i j = dotProd (Z i) (Z j)`. -/
def dotProd {n : ℕ} (u v : Fin n → R) : R :=
  ∑ k : Fin n, u k * v k

/-- Scalar multiplication distributes over a finite sum. -/
private theorem mul_sum_local {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : R) (f : ι → R) :
    a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i := by
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih => simp only [sum_insert hx, mul_add, ih]

private theorem sum_mul_local {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → R) (a : R) :
    (∑ i ∈ s, f i) * a = ∑ i ∈ s, f i * a := by
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih => simp only [sum_insert hx, add_mul, ih]

private theorem sum_swap {ι κ : Type*} [DecidableEq ι] (s : Finset ι) (t : Finset κ)
    (f : ι → κ → R) :
    (∑ i ∈ s, ∑ k ∈ t, f i k) = ∑ k ∈ t, ∑ i ∈ s, f i k := by
  induction s using Finset.induction with
  | empty => simp only [sum_empty, sum_const_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, ih, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by rw [sum_insert ha]

theorem dotProd_symm {n : ℕ} (u v : Fin n → R) : dotProd u v = dotProd v u := by
  unfold dotProd
  refine sum_congr rfl fun k _ => ?_
  ring

/-- Fold a linear combination of witness rows through the pairwise garbage matrix `G`. -/
theorem dotProd_bilinear_fold {n r : ℕ} (Z : Fin r → Fin n → R) (c : Fin r → R)
    (G : Fin r → Fin r → R) (hG : ∀ i j, G i j = dotProd (Z i) (Z j)) :
    dotProd (fun k => ∑ i : Fin r, c i * Z i k) (fun k => ∑ j : Fin r, c j * Z j k) =
      ∑ i : Fin r, ∑ j : Fin r, c i * c j * G i j := by
  unfold dotProd
  have hdistrib :
      ∑ k : Fin n, (∑ i : Fin r, c i * Z i k) * (∑ j : Fin r, c j * Z j k) =
        ∑ k : Fin n, ∑ i : Fin r, ∑ j : Fin r, (c i * Z i k) * (c j * Z j k) := by
    refine sum_congr rfl fun k _ => ?_
    rw [sum_mul_local (univ : Finset (Fin r))]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum_local (univ : Finset (Fin r))]
  rw [hdistrib]
  have hassoc :
      ∀ (k : Fin n) (i j : Fin r),
        (c i * Z i k) * (c j * Z j k) = c i * c j * (Z i k * Z j k) := by
    intro k i j
    ring
  simp_rw [hassoc]
  have hswap :
      ∑ k : Fin n, ∑ i : Fin r, ∑ j : Fin r, c i * c j * (Z i k * Z j k) =
        ∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin n, c i * c j * (Z i k * Z j k) := by
    rw [sum_swap (univ : Finset (Fin n)) (univ : Finset (Fin r))
      (fun k i => ∑ j : Fin r, c i * c j * (Z i k * Z j k))]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_swap (univ : Finset (Fin n)) (univ : Finset (Fin r))
      (fun k j => c i * c j * (Z i k * Z j k))]
  rw [hswap]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← mul_sum_local (univ : Finset (Fin n)) (c i * c j) (fun k => Z i k * Z j k)]
  rw [hG i j]
  unfold dotProd
  rfl

/-- Two rows: symmetry `G01 = G10` collapses four garbage terms to the upper triangle.
LaBRADOR therefore commits only to the `r(r + 1) / 2` entries on and above the diagonal. -/
theorem symmetric_garbage_upper_triangle_two (c0 c1 G00 G01 G10 G11 : R) (hsym : G01 = G10) :
    c0 * c0 * G00 + c0 * c1 * G01 + c1 * c0 * G10 + c1 * c1 * G11 =
      c0 ^ 2 * G00 + 2 * c0 * c1 * G01 + c1 ^ 2 * G11 := by
  rw [hsym]
  ring

/-- A batch of zero constant-term claims stays zero under arbitrary challenges. -/
theorem constant_term_batching_sound {s : ℕ} (claim : Fin s → R) (α : Fin s → R)
    (hzero : ∀ t : Fin s, claim t = 0) :
    ∑ t : Fin s, α t * claim t = 0 := by
  apply sum_eq_zero
  intro t _
  rw [hzero t, mul_zero]

end VerifiedLabrador
