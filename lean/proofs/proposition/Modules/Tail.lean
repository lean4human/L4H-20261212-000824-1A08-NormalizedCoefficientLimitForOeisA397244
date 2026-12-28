import Ratio
namespace Hanna
open Finset

theorem step_div {n k : ℕ} (hk : 1 ≤ k) (hu : k < n) :
    cap n (k+1) = cap n k * (3*n) / ((k:ℝ)*((n:ℝ)-k+1)^2) := by
  have p : (0:ℝ) < k := by exact_mod_cast hk
  have q : (k:ℝ) < n := by exact_mod_cast hu
  have r : 0 < (n:ℝ)-k+1 := by linarith
  rw [eq_div_iff (by positivity),← mul_assoc,cap_step hk hu]

theorem cap_four {n : ℕ} (hn : 101 ≤ n) : cap n 4 ≤ 10/(n:ℝ)^2 := by
  have h : (101:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := by linarith
  have q : 0 < (n:ℝ)-1 := by linarith
  have r : 0 < (n:ℝ)-2 := by linarith
  have one : cap n 1 = 2*n := by
    have t : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    simp [cap,Nat.sub_add_cancel (show 1 ≤ n by omega),div_self t.ne']
  have eq : cap n 4 = 9*(n:ℝ)^2 / (((n:ℝ)-1)*((n:ℝ)-2))^2 := by
    rw [step_div (k:=3) (by omega) (by omega),step_div (k:=2) (by omega) (by omega),
      step_div (k:=1) (by omega) (by omega),one]
    push_cast
    rw [show (n:ℝ)-3+1=n-2 by ring,show (n:ℝ)-2+1=n-1 by ring,sub_add_cancel]
    field_simp
    ring
  rw [eq,div_le_div_iff₀ (by positivity) (by positivity)]
  have b : 96/100*(n:ℝ)^2 ≤ ((n:ℝ)-1)*((n:ℝ)-2) := by nlinarith
  have c := pow_le_pow_left₀ (by positivity) b 2
  linarith only [c,sq_nonneg ((n:ℝ)^2)]

theorem small_tail {n : ℕ} (hn : 101 ≤ n) (i : ℕ) (hi : 4 ≤ i) (hu : i ≤ n) :
    (∑ k ∈ Ico i (n+1), cap n k) ≤ 5*cap n i := by
  induction hu using Nat.decreasingInduction with
  | self => simpa using (show cap n n ≤ 5*cap n n by linarith [cap_nonneg n n])
  | of_succ j hj ih =>
    rw [sum_eq_sum_Ico_succ_bot (by omega : j < n+1)]
    linarith [ih (by omega),cap_ratio hn hi hj]

theorem tail {n : ℕ} (hn : 101 ≤ n) :
    (∑ k ∈ Ico 4 (n+1), cap n k) ≤ 11/(n:ℝ)^2 := by
  have x : (101:ℝ) ≤ n := by exact_mod_cast hn
  have e := cap_step (n:=n) (k:=4) (by omega) (by omega)
  push_cast at e
  have a : 300*(n:ℝ) ≤ 4*((n:ℝ)-4+1)^2 := by nlinarith
  have b : 100*cap n 5 ≤ cap n 4 := by
    apply le_of_mul_le_mul_right _ (show 0 < 3*(n:ℝ) by linarith)
    linarith only [mul_le_mul_of_nonneg_left a (cap_nonneg n 5),e]
  rw [sum_eq_sum_Ico_succ_bot (by omega : 4 < n+1)]
  have c := small_tail hn 5 (by omega) (by omega)
  have d := cap_four hn
  rw [div_eq_mul_inv] at d ⊢
  linarith [cap_nonneg n 4]
end Hanna
