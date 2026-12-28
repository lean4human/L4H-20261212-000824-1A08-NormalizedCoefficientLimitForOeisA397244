import General
import Mathlib.Data.Nat.Choose.Bounds
namespace Hanna

theorem weight_two (n : ℕ) (hn : 1 ≤ n) : weight n 2 = n*(2*(n:ℤ)-1) := by
  have h := weight_id (n:=n) (k:=1) (by omega)
  simp only [Nat.choose_one_right, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
  linarith

theorem weight_three (n : ℕ) (hn : 1 ≤ n) :
    weight n 3 * 3 = (4*(n:ℤ)-1)*n*(2*(n:ℤ)-1) := by
  have h := weight_id (n:=n) (k:=2) (by omega)
  have w := congrArg (fun x : ℕ => (x : ℤ)) (Nat.choose_succ_right_eq (2*n) 1)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at w
  simp only [Nat.choose_one_right,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at w h
  norm_num at w
  have b : ((2*n).choose 2:ℤ) = n*(2*(n:ℤ)-1) := by linarith
  rw [b] at h
  linear_combination h

theorem weight_est (n k : ℕ) (hk : 2 ≤ k) (hu : k ≤ n) :
    (weight n k:ℝ) ≤ (2*(n:ℝ))^k / ((k-1).factorial:ℝ) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have h : (weight n (j+1):ℝ) * ((j:ℝ)+1) =
      (2*(n:ℝ)*j-1)*((2*n).choose j:ℝ) := by
    exact_mod_cast weight_id (n:=n) (k:=j) (by omega)
  have b : ((2*n).choose j:ℝ) ≤ (2*(n:ℝ))^j / (j.factorial:ℝ) := by
    simpa using (Nat.choose_le_pow_div (α:=ℝ) j (2*n))
  rw [Nat.succ_eq_add_one,Nat.add_sub_cancel]
  apply le_of_mul_le_mul_right _ (show 0 < (j:ℝ)+1 by positivity)
  rw [h]
  calc
    _ ≤ (2*(n:ℝ)*((j:ℝ)+1))*((2*n).choose j:ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*(n:ℝ)*((j:ℝ)+1))).trans_eq
      (by rw [pow_succ]; ring)
end Hanna
