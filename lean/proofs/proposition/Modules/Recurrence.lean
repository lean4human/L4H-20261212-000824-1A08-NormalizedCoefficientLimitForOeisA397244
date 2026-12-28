import Series
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
namespace Hanna
open PowerSeries Finset
noncomputable section
def U : PowerSeries ℤ := generatingSeries - 1
def term (n k : ℕ) := coeff n (U ^ k)
def weight (n k : ℕ) : ℤ :=
  (2*(n:ℤ)-1)*((2*n+1).choose k : ℤ) - 2*(n:ℤ)*((2*n).choose k : ℤ)

theorem vanish {n k : ℕ} (h : n < k) : term n k = 0 := by
  have hu : X ∣ U := by
    rw [X_dvd_iff]
    simp [U, generatingSeries, a]
  exact (X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hu k)) n h

theorem power_coeff (n m : ℕ) (h : n ≤ m) :
    coeff n (generatingSeries^m) =
    ∑ k ∈ range (n+1), term n k * (m.choose k : ℤ) := by
  have id : generatingSeries = U + 1 := by simp [U]
  rw [id, add_pow, map_sum]
  simp only [one_pow, mul_one, coeff_mul_natCast]
  symm
  exact sum_subset (range_mono (Nat.succ_le_succ h)) (fun k _ hk => by
    rw [vanish (show n < k by simp at hk; omega),zero_mul])

theorem expansion (n : ℕ) (hn : 1 < n) :
    a n = ∑ k ∈ Ico 2 (n+1), weight n k * term n k := by
  have h := generating_equation.2.2 n hn
  rw [power_coeff n _ (by omega), power_coeff n _ (by omega)] at h
  have eq : (∑ k ∈ range (n+1), weight n k * term n k) = 0 := by
    simp only [weight,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
    simp_rw [mul_comm (_ : ℤ) (term n _)]
    linear_combination -h
  have f : term n 0 = 0 := by simp [term,coeff_one,show n ≠ 0 by omega]
  have g : term n 1 = a n := by
    simp [term,U,coeff_one,show n ≠ 0 by omega,generatingSeries]
  have r : weight n 1 = -1 := by simp [weight]; ring
  rw [← sum_range_add_sum_Ico (f:=fun k => weight n k * term n k)
    (show 2 ≤ n+1 by omega),sum_range_succ,sum_range_one,f,g,r] at eq
  linear_combination -eq

theorem weight_id {n k : ℕ} (hk : k ≤ 2*n) :
    weight n (k+1) * ((k:ℤ)+1) = (2*(n:ℤ)*k-1)*((2*n).choose k : ℤ) := by
  have w := congrArg (fun x : ℕ => (x : ℤ)) (Nat.choose_succ_right_eq (2*n) k)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hk] at w
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at w
  unfold weight
  rw [Nat.choose_succ_succ',Nat.cast_add]
  linear_combination -w
end
end Hanna
