import Tail
import Triple
namespace Hanna
open Finset
noncomputable def scale (n : ℕ) : ℝ := 4 / (4^n*(n.factorial:ℝ)^2)
noncomputable def part (n k : ℕ) : ℝ := scale n * weight n k * term n k

theorem scale_pos (n : ℕ) : 0 < scale n := by
  have : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  unfold scale
  positivity

theorem normalized_eq (n : ℕ) : normalized n = scale n * (a n:ℝ) := by
  unfold normalized scale
  ring

theorem scaled_est {n k : ℕ} (h : Small n) (hk : 2 ≤ k) (hu : k ≤ n) :
    0 ≤ part n k ∧ part n k ≤ 2*cap n k := by
  have w : 0 ≤ (weight n k:ℝ) := by exact_mod_cast weight_nonneg hk hu
  have t : 0 ≤ term n k ∧ term n k ≤ 2^k * 4^(n-k) * 3^(k-1) * ((n-k+1).factorial:ℤ)^2 :=
    all_est h k n (by omega) hu (Or.inr ⟨le_rfl,hk⟩)
  have l : 0 ≤ (term n k:ℝ) := by exact_mod_cast t.1
  have u : (term n k:ℝ) ≤ 2^k * 4^(n-k) * 3^(k-1) * ((n-k+1).factorial:ℝ)^2 := by exact_mod_cast t.2
  have p := scale_pos n
  unfold part
  refine ⟨by positivity,(mul_le_mul (mul_le_mul_of_nonneg_left (weight_est n k hk hu) p.le)
    u l (by positivity)).trans_eq ?_⟩
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hg : 0 < ((k-1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  unfold scale cap
  rw [show (4:ℝ)^n = 4^(n-k) * 4^k by rw [← pow_add,Nat.sub_add_cancel hu],
    show (4:ℝ)^k = (2^k)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num,
    div_pow,show (2:ℝ)^k=2^(k-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k)]]
  field_simp
  ring

theorem decompose {n : ℕ} (hn : 101 ≤ n) (h : Small n) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 22/(n:ℝ)^2 ∧ normalized n = part n 2 + part n 3 + r := by
  let f := part n
  have b : ∀ k ∈ Ico 4 (n+1), 0 ≤ f k ∧ f k ≤ 2*cap n k := by
    intro k hk
    obtain ⟨l,u⟩ := mem_Ico.mp hk
    exact scaled_est h (by omega) (by omega)
  refine ⟨∑ k ∈ Ico 4 (n+1), f k,sum_nonneg (fun k hk => (b k hk).1),?_,?_⟩
  · refine (sum_le_sum (fun k hk => (b k hk).2)).trans ?_
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (tail hn) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  · rw [normalized_eq,expansion n (by omega)]
    push_cast
    rw [mul_sum,sum_eq_sum_Ico_succ_bot (show 2 < n+1 by omega),
      sum_eq_sum_Ico_succ_bot (show 3 < n+1 by omega)]
    simp only [part,f,mul_assoc,add_assoc]
end Hanna
