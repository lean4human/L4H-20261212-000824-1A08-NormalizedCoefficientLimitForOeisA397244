import Convolve
import Factorials
import Assemble
namespace Hanna
open Finset PowerSeries
def Small (n : ℕ) := ∀ i, 1 ≤ i → i < n →
  0 ≤ a i ∧ a i ≤ 2 * 4^(i-1) * (i.factorial:ℤ)^2

theorem small_of_normalized (n : ℕ)
    (h : ∀ i, 1 ≤ i → i < n → 0 ≤ normalized i ∧ normalized i ≤ 2) : Small n := by
  intro i hi hu
  obtain ⟨l,u⟩ := h i hi hu
  have hf : 0 < (i.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos i
  have hp : 0 < (4:ℝ)^i * (i.factorial:ℝ)^2 := by positivity
  unfold normalized at l u
  rw [← mul_div_assoc,le_div_iff₀ hp,zero_mul] at l
  rw [← mul_div_assoc,div_le_iff₀ hp] at u
  rw [show (4:ℝ)^i = 4^(i-1)*4 by rw [← pow_succ, Nat.sub_add_cancel hi]] at u
  constructor
  · exact_mod_cast (show 0 ≤ (a i:ℝ) by linarith)
  · exact_mod_cast (show (a i:ℝ) ≤ 2*4^(i-1)*(i.factorial:ℝ)^2 by linarith)

theorem short_convolution (n k : ℕ) (hk : 1 ≤ k) (hn : k < n) :
    term n (k+1) = ∑ i ∈ Ico 1 (n-k+1), a i * term (n-i) k := by
  rw [convolution n k hk]
  symm
  apply sum_subset
  · intro i hi
    simp only [mem_Ico] at *
    omega
  · intro i hi he
    simp only [mem_Ico] at hi he
    rw [vanish (by omega),mul_zero]

theorem all_est {N : ℕ} (h : Small N) (k n : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) (ht : n < N ∨ (n ≤ N ∧ 2 ≤ k)) :
    0 ≤ term n k ∧ term n k ≤ 2^k * 4^(n-k) * 3^(k-1) * ((n-k+1).factorial:ℤ)^2 := by
  induction k, hk using Nat.le_induction generalizing n with
  | base =>
    have ht : n < N := by omega
    simpa [term,base_term,show n ≠ 0 by omega,Nat.sub_add_cancel hn] using
      (show 0 ≤ term n 1 ∧ term n 1 ≤ 2*4^(n-1)*(n.factorial:ℤ)^2 by
        simpa [term,base_term,show n ≠ 0 by omega] using h n hn ht)
  | succ k hk ih =>
    rw [short_convolution n k hk hn]
    let c : ℤ := 2^(k+1) * 4^(n-(k+1)) * 3^(k-1)
    have p : 0 ≤ c := by unfold c; positivity
    have b : ∀ i ∈ Ico 1 (n-k+1), 0 ≤ a i * term (n-i) k ∧
        a i * term (n-i) k ≤ c * (fk (n-k+1) i : ℤ) := by
      intro i hi
      obtain ⟨l,u⟩ := mem_Ico.mp hi
      obtain ⟨al,au⟩ := h i l (by omega)
      obtain ⟨tl,tu⟩ := ih (n-i) (by omega) (Or.inl (by omega))
      refine ⟨mul_nonneg al tl,(mul_le_mul au tu tl (al.trans au)).trans_eq ?_⟩
      unfold c fk
      rw [Nat.cast_pow,Nat.cast_mul,show n-k+1-i = n-i-k+1 by omega,
        show n-(k+1) = i-1+(n-i-k) by omega,pow_add,pow_succ]
      ring
    refine ⟨sum_nonneg (fun i hi => (b i hi).1), (sum_le_sum (fun i hi => (b i hi).2)).trans ?_⟩
    rw [← mul_sum,← Nat.cast_sum]
    have t := two_est (n-k+1) (by omega)
    rw [Nat.add_sub_cancel] at t
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℤ) |>.mpr t) p).trans_eq ?_
    unfold c
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat, Nat.add_sub_cancel,
      show n-(k+1)+1 = n-k by omega,show (3:ℤ)^k = 3^(k-1)*3 by
        rw [← pow_succ,Nat.sub_add_cancel hk]]
    ring
end Hanna
