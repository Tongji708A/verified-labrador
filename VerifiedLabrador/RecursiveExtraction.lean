import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
# Recursive extraction for LaBRADOR

Radix-`b` limb reconstruction over `ℤ`, and knowledge extraction of a linear
witness and of the quadratic garbage coefficient from several challenge
evaluations in a commutative ring. Extraction uses that consecutive challenge
differences are units. The product ring `ℤ × ℤ` supplies an explicit obstruction
when a challenge difference is a nonunit zero-divisor.
-/

namespace VerifiedLabrador

/-- Two-limb radix-`b` reconstruction: remainder and quotient recover `z`, and
the remainder lies in `{0, …, b - 1}`. -/
theorem base_b_two_limb_reconstruct (z b : ℤ) (hb : 0 < b) :
    z % b + b * (z / b) = z ∧ 0 ≤ z % b ∧ z % b < b :=
  ⟨Int.emod_add_mul_ediv z b, Int.emod_nonneg z hb.ne', Int.emod_lt_of_pos z hb⟩

/-- Difference of two affine folds `z0 + c • z1` isolates `(c1 - c2) * z1`. -/
theorem labrador_fold_difference {R : Type*} [CommRing R]
    (z0 z1 c1 c2 z_fold1 z_fold2 : R)
    (h1 : z_fold1 = z0 + c1 * z1) (h2 : z_fold2 = z0 + c2 * z1) :
    z_fold1 - z_fold2 = (c1 - c2) * z1 := by
  rw [h1, h2]
  ring

/-- From two openings and a unit inverse of `c1 - c2`, recover both witnesses. -/
theorem labrador_two_challenge_witness_extract {R : Type*} [CommRing R]
    (z0 z1 c1 c2 inv z_fold1 z_fold2 : R)
    (h1 : z_fold1 = z0 + c1 * z1) (h2 : z_fold2 = z0 + c2 * z1)
    (hinv : inv * (c1 - c2) = 1) :
    z1 = inv * (z_fold1 - z_fold2) ∧
      z0 = z_fold1 - c1 * (inv * (z_fold1 - z_fold2)) := by
  have hdiff : z_fold1 - z_fold2 = (c1 - c2) * z1 :=
    labrador_fold_difference z0 z1 c1 c2 z_fold1 z_fold2 h1 h2
  have hz1 : z1 = inv * (z_fold1 - z_fold2) := by
    calc
      z1 = (inv * (c1 - c2)) * z1 := by rw [hinv, one_mul]
      _ = inv * ((c1 - c2) * z1) := by rw [mul_assoc]
      _ = inv * (z_fold1 - z_fold2) := by rw [← hdiff]
  refine ⟨hz1, ?_⟩
  calc
    z0 = z_fold1 - c1 * z1 := by rw [h1]; ring
    _ = z_fold1 - c1 * (inv * (z_fold1 - z_fold2)) := by rw [hz1]

/-- One quadratic garbage evaluation `G(x) = G00 + 2 x G01 + x² G11`. -/
def garbageEval {R : Type*} [CommRing R] (G00 G01 G11 x : R) : R :=
  G00 + 2 * x * G01 + x ^ 2 * G11

/-- Subtracting two garbage evaluations factors through the challenge gap. -/
theorem garbage_eval_difference {R : Type*} [CommRing R]
    (G00 G01 G11 x a : R) :
    garbageEval G00 G01 G11 x - garbageEval G00 G01 G11 a =
      (x - a) * (2 * G01 + (x + a) * G11) := by
  simp only [garbageEval]
  ring

/-- Clearing a unit gap `u * (x - a) = 1` yields the first divided difference. -/
theorem garbage_divided_difference {R : Type*} [CommRing R]
    (G00 G01 G11 x a u Yx Ya : R)
    (hx : garbageEval G00 G01 G11 x = Yx)
    (ha : garbageEval G00 G01 G11 a = Ya)
    (hu : u * (x - a) = 1) :
    u * (Yx - Ya) = 2 * G01 + (x + a) * G11 := by
  have hdiff :
      Yx - Ya = (x - a) * (2 * G01 + (x + a) * G11) := by
    rw [← hx, ← ha]
    exact garbage_eval_difference G00 G01 G11 x a
  calc
    u * (Yx - Ya) = u * ((x - a) * (2 * G01 + (x + a) * G11)) := by rw [hdiff]
    _ = (u * (x - a)) * (2 * G01 + (x + a) * G11) := by rw [← mul_assoc]
    _ = 2 * G01 + (x + a) * G11 := by rw [hu, one_mul]

/-- Three challenge points with unit consecutive gaps determine `G11`. -/
theorem labrador_garbage_three_challenge_extract {R : Type*} [CommRing R]
    (G00 G01 G11 x0 x1 x2 Y0 Y1 Y2 u01 u02 u12 : R)
    (hy0 : garbageEval G00 G01 G11 x0 = Y0)
    (hy1 : garbageEval G00 G01 G11 x1 = Y1)
    (hy2 : garbageEval G00 G01 G11 x2 = Y2)
    (hu01 : u01 * (x1 - x0) = 1)
    (hu02 : u02 * (x2 - x0) = 1)
    (hu12 : u12 * (x2 - x1) = 1) :
    G11 = u12 * (u02 * (Y2 - Y0) - u01 * (Y1 - Y0)) := by
  have h01 : u01 * (Y1 - Y0) = 2 * G01 + (x1 + x0) * G11 :=
    garbage_divided_difference G00 G01 G11 x1 x0 u01 Y1 Y0 hy1 hy0 hu01
  have h02 : u02 * (Y2 - Y0) = 2 * G01 + (x2 + x0) * G11 :=
    garbage_divided_difference G00 G01 G11 x2 x0 u02 Y2 Y0 hy2 hy0 hu02
  have hstep : u02 * (Y2 - Y0) - u01 * (Y1 - Y0) = (x2 - x1) * G11 := by
    rw [h01, h02]
    ring
  calc
    G11 = (u12 * (x2 - x1)) * G11 := by rw [hu12, one_mul]
    _ = u12 * ((x2 - x1) * G11) := by rw [mul_assoc]
    _ = u12 * (u02 * (Y2 - Y0) - u01 * (Y1 - Y0)) := by rw [← hstep]

/-- In `ℤ × ℤ` the nonunit `(1, 0)` kills the nonzero witness `(0, 1)`, so a
single subtraction of folds does not determine that witness. -/
theorem crt_nonunit_challenge_obstruction :
    let δ : ℤ × ℤ := (1, 0)
    let w : ℤ × ℤ := (0, 1)
    δ * w = 0 ∧ w ≠ 0 ∧ ¬ IsUnit δ := by
  refine ⟨rfl, ?_, ?_⟩
  · decide
  · intro hunit
    rcases hunit with ⟨u, hu⟩
    have hmul : ((1, 0) : ℤ × ℤ) * (↑(u⁻¹) : ℤ × ℤ) = 1 := by
      rw [← hu]
      exact Units.mul_inv u
    have hsnd := congrArg Prod.snd hmul
    simp only [Prod.snd_mul, Prod.snd_one] at hsnd
    simp at hsnd

end VerifiedLabrador
