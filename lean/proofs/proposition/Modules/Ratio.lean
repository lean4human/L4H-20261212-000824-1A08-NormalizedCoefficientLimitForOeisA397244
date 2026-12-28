import Weights
namespace Hanna
noncomputable def cap (n k : ℕ) : ℝ :=
  (2*(n:ℝ))^k / ((k-1).factorial:ℝ) * (3/2:ℝ)^(k-1) *
  (((n-k+1).factorial:ℝ)/(n.factorial:ℝ))^2

theorem cap_nonneg (n k : ℕ) : 0 ≤ cap n k := by unfold cap; positivity

theorem cap_step {n k : ℕ} (hk : 1 ≤ k) (hu : k < n) :
    cap n (k+1) * (k:ℝ) * ((n:ℝ)-k+1)^2 = cap n k * (3*n) := by
  have h : k.factorial = k*(k-1).factorial := by
    simpa only [Nat.sub_add_cancel hk] using Nat.factorial_succ (k-1)
  have p : (0:ℝ) < k := by exact_mod_cast hk
  have q : 0 < ((k-1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have t : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  unfold cap
  rw [Nat.add_sub_cancel,show n-(k+1)+1=n-k by omega,h,Nat.factorial_succ (n-k),
    Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_sub hu.le,Nat.cast_one,
    show (3/2:ℝ)^k=(3/2:ℝ)^(k-1)*(3/2) by rw [← pow_succ,Nat.sub_add_cancel hk],
    pow_succ]
  field_simp

theorem cap_ratio {n k : ℕ} (hn : 101 ≤ n) (hk : 4 ≤ k) (hu : k < n) :
    cap n (k+1) ≤ (4/5:ℝ)*cap n k := by
  have x : (101:ℝ) ≤ n := by exact_mod_cast hn
  have y : (4:ℝ) ≤ k := by exact_mod_cast hk
  have z : (k:ℝ)+1 ≤ n := by exact_mod_cast hu
  have d : 15*(n:ℝ) ≤ 4*k*((n:ℝ)-k+1)^2 := by
    by_cases e : (k:ℝ) ≤ n/2
    · have a : (n:ℝ) ≤ ((n:ℝ)-k+1)^2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right y (sq_nonneg ((n:ℝ)-k+1))]
    by_cases f : (k:ℝ) ≤ n-2
    · have a : (9:ℝ) ≤ ((n:ℝ)-k+1)^2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left a (show 0 ≤ (k:ℝ) by linarith)]
    have a : (4:ℝ) ≤ ((n:ℝ)-k+1)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left a (show 0 ≤ (k:ℝ) by linarith)]
  have p : 0 < (k:ℝ) := by linarith
  have q : 0 < (n:ℝ)-k+1 := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)*((n:ℝ)-k+1)^2 by positivity)
  rw [← mul_assoc,cap_step (by omega) hu]
  linarith only [mul_le_mul_of_nonneg_right d (cap_nonneg n k)]
end Hanna
