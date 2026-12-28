import Ends
namespace Hanna
open Finset

theorem pair_two : term 2 2 = 1 := by
  rw [pair_eq,show Ico 1 2 = {1} by decide,sum_singleton]
  norm_num [a]

theorem triple_est {N n : ℕ} (h : Small N) (ht : n ≤ N) (hn : 21 ≤ n) :
    ∃ r : ℤ, 0 ≤ r ∧ r ≤ 320 * 4^(n-3) * ((n-3).factorial:ℤ)^2 ∧
      term n 3 = 3*a (n-2) + r := by
  let f := fun i => a i * term (n-i) 2
  let c : ℤ := 24*4^(n-3)
  have hc : 0 ≤ c := by unfold c; positivity
  have b : ∀ i ∈ Ico 2 (n-2), 0 ≤ f i ∧ f i ≤ c * (fk (n-1) i:ℤ) := by
    intro i hi
    obtain ⟨l,u⟩ := mem_Ico.mp hi
    obtain ⟨al,au⟩ := h i (by omega) (by omega)
    obtain ⟨bl,bu⟩ := all_est h 2 (n-i) (by omega) (by omega) (Or.inl (by omega))
    refine ⟨mul_nonneg al bl,(mul_le_mul au bu bl (al.trans au)).trans_eq ?_⟩
    unfold c fk
    rw [Nat.cast_pow,Nat.cast_mul,show n-1-i=n-i-2+1 by omega,
      show n-3 = i-1+(n-i-2) by omega,pow_add]
    norm_num
    ring
  obtain ⟨s,sl,su,se⟩ := pair_est (n:=n-1) h (by omega) (by omega)
  rw [show n-1-2=n-3 by omega] at su
  rw [show n-1-1=n-2 by omega] at se
  have mid : (∑ i ∈ Ico 2 (n-2), f i) ≤ 240*4^(n-3)*((n-3).factorial:ℤ)^2 := by
    refine (sum_le_sum (fun i hi => (b i hi).2)).trans ?_
    rw [← mul_sum,← Nat.cast_sum]
    have m := binary_interior (n-1) (by omega)
    rw [show n-1-2=n-3 by omega,show n-1-1=n-2 by omega] at m
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℤ) |>.mpr m) hc).trans_eq ?_
    unfold c
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  refine ⟨s+∑ i ∈ Ico 2 (n-2), f i,add_nonneg sl (sum_nonneg (fun i hi => (b i hi).1)),?_,?_⟩
  · linarith only [mid,su,sl]
  · rw [short_convolution n 2 (by omega) (by omega)]
    change (∑ i ∈ Ico 1 (n-2+1), f i) = _
    rw [sum_Ico_succ_top (show 1 ≤ n-2 by omega),
      sum_eq_sum_Ico_succ_bot (show 1 < n-2 by omega)]
    unfold f
    rw [show n-(n-2) = 2 by omega,pair_two,se,show a 1 = 1 by rw [a]]
    ring
end Hanna
