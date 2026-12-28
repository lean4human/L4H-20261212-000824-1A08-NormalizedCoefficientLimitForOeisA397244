import Scaled
namespace Hanna
theorem scale_cancel (n : ℕ) :
    scale n * (4^n*(n.factorial:ℝ)^2) = 4 := by
  have h : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  exact div_mul_cancel₀ _ (by positivity)

theorem prev {n : ℕ} (hn : 1 ≤ n) :
    scale (n-1) = scale n * 4 * (n:ℝ)^2 := by
  have f : n.factorial = n*(n-1).factorial := by
    simpa only [Nat.sub_add_cancel hn] using Nat.factorial_succ (n-1)
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have t : 0 < ((n-1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  unfold scale
  rw [f,Nat.cast_mul,show (4:ℝ)^n = 4^(n-1)*4 by rw [← pow_succ,Nat.sub_add_cancel hn]]
  field_simp

theorem binary_part {n : ℕ} (hn : 101 ≤ n) (h : Small n) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 22/(n:ℝ)^2 ∧
      part n 2 = (1-1/(2*(n:ℝ)))*normalized (n-1)+r := by
  obtain ⟨s,sl,su,se⟩ := pair_est h le_rfl (by omega)
  have x : (101:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := by linarith
  have q : 0 < (n:ℝ)-1 := by linarith
  have w : (weight n 2:ℝ) = n*(2*(n:ℝ)-1) := by exact_mod_cast weight_two n (by omega)
  have a : 0 ≤ (weight n 2:ℝ) := by rw [w]; nlinarith
  have b : (weight n 2:ℝ) ≤ 2*(n:ℝ)^2 := by rw [w]; nlinarith
  have u : (s:ℝ) ≤ 40*4^(n-2)*((n-2).factorial:ℝ)^2 := by exact_mod_cast su
  have l : 0 ≤ (s:ℝ) := by exact_mod_cast sl
  have t := scale_pos n
  refine ⟨scale n * weight n 2 * s,by positivity,?_,?_⟩
  · refine (mul_le_mul (mul_le_mul_of_nonneg_left b t.le) u l (by positivity)).trans ?_
    rw [le_div_iff₀ (by positivity)]
    have c := scale_cancel (n-2)
    rw [show n-2=n-1-1 by omega] at c
    rw [prev (by omega : 1 ≤ n-1),prev (by omega : 1 ≤ n),Nat.cast_sub (by omega),
      Nat.cast_one,show n-1-1=n-2 by omega] at c
    have e : 80*(n:ℝ)^2 ≤ 88*((n:ℝ)-1)^2 := by nlinarith
    have f := mul_le_mul_of_nonneg_right e (show 0 ≤ scale n * (n:ℝ)^2 *
      4^(n-2)*((n-2).factorial:ℝ)^2 by positivity)
    linarith only [c,f]
  · unfold part
    rw [se,normalized_eq,prev (by omega),w]
    push_cast
    field_simp
    ring
end Hanna
