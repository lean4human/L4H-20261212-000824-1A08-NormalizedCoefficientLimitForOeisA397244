/- Adapted from the-omega-institute/trureturing at 716c2c4ca7c7757615aa991f3880ba673c2f1a58, Apache-2.0.
   DiagonalPowerRatioAllOdd and QuadraticPowerDiagonalFibbinaryParity.
   Retain only the multiplier and integer series construction, changing namespace. -/
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
namespace Hanna
open PowerSeries
section
variable {R : Type*} [CommRing R]

private def Agree (n : ℕ) (A B : PowerSeries R) : Prop :=
  ∀ k < n, coeff k A = coeff k B

private theorem agree_iff (n : ℕ) (A B : PowerSeries R) :
    Agree n A B ↔ (X : PowerSeries R) ^ n ∣ A - B := by
  simp [Agree, X_pow_dvd_iff, map_sub, sub_eq_zero]

private theorem agree_pow {n : ℕ} {A B : PowerSeries R}
    (h : Agree n A B) (m : ℕ) : Agree n (A ^ m) (B ^ m) :=
  (agree_iff _ _ _).mpr (((agree_iff _ _ _).mp h).trans (sub_dvd_pow_sub_pow A B m))

private theorem leading_mul {n : ℕ} {U : PowerSeries R}
    (h : X ^ n ∣ U) (V : PowerSeries R) :
    coeff n (U * V) = coeff n U * constantCoeff V := by
  obtain ⟨W, rfl⟩ := h
  rw [mul_assoc]
  have hc (T : PowerSeries R) : coeff n (X ^ n * T) = constantCoeff T := by
    simpa only [zero_add, coeff_zero_eq_constantCoeff] using coeff_X_pow_mul T n 0
  rw [hc, hc, map_mul]

-- The first coefficient where two unit series differ enters the m-th power with multiplier m.
theorem diagonal_multiplier {n : ℕ} {A B : PowerSeries R}
    (hA : constantCoeff A = 1) (hB : constantCoeff B = 1)
    (h : Agree n A B) (m : ℕ) :
    coeff n (A ^ m) - coeff n (B ^ m) =
      (m : R) * (coeff n A - coeff n B) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow := (agree_iff _ _ _).mp (agree_pow h m)
    have hd := (agree_iff _ _ _).mp h
    have he : A ^ (m + 1) - B ^ (m + 1) =
        (A ^ m - B ^ m) * A + (A - B) * B ^ m := by ring
    rw [← map_sub, he, map_add, leading_mul hpow, leading_mul hd]
    simp only [map_sub, map_pow, hA, hB, one_pow, mul_one, ih, Nat.cast_add,
      Nat.cast_one]
    ring

end
noncomputable def a : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | n + 2 =>
    let P : PowerSeries ℤ := mk fun j => if _h : j < n + 2 then a j else 0
    (2 * (n + 2) - 1 : ℤ) * coeff (n + 2) (P ^ (2 * (n + 2) + 1)) -
      (2 * (n + 2) : ℤ) * coeff (n + 2) (P ^ (2 * (n + 2)))
termination_by n => n

noncomputable def generatingSeries : PowerSeries ℤ := mk a

noncomputable def strictPrefix (n : ℕ) : PowerSeries ℤ :=
  mk fun j => if j < n then a j else 0

private theorem recurrence (n : ℕ) (hn : 1 < n) :
    a n = (2 * (n : ℤ) - 1) * coeff n (strictPrefix n ^ (2 * n + 1)) -
      (2 * (n : ℤ)) * coeff n (strictPrefix n ^ (2 * n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [a]
  rfl

private theorem zero_coeff : coeff 0 generatingSeries = 1 := by
  simp [generatingSeries, a]

private theorem one_coeff : coeff 1 generatingSeries = 1 := by
  simp [generatingSeries, a]

theorem generating_equation : coeff 0 generatingSeries = 1 ∧
    coeff 1 generatingSeries = 1 ∧ ∀ n : ℕ, 1 < n →
      (2 * (n : ℤ)) * coeff n (generatingSeries ^ (2 * n)) =
        (2 * (n : ℤ) - 1) * coeff n (generatingSeries ^ (2 * n + 1)) := by
  refine ⟨zero_coeff, one_coeff, ?_⟩
  intro n hn
  have ha : constantCoeff generatingSeries = 1 := by
    simpa only [coeff_zero_eq_constantCoeff] using zero_coeff
  have hp : constantCoeff (strictPrefix n) = 1 := by simp [strictPrefix, a]; omega
  have hag : ∀ j < n, coeff j generatingSeries = coeff j (strictPrefix n) := by
    intro j hj
    simp [generatingSeries, strictPrefix, hj]
  have h2 := diagonal_multiplier ha hp hag (2 * n)
  have h3 := diagonal_multiplier ha hp hag (2 * n + 1)
  have hr := recurrence n hn
  simp only [generatingSeries, strictPrefix, coeff_mk, lt_self_iff_false, ite_false,
    sub_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h2 h3
  dsimp only [generatingSeries, strictPrefix] at hr ⊢
  linear_combination (2 * (n : ℤ)) * h2 - (2 * (n : ℤ) - 1) * h3 + hr


end Hanna
