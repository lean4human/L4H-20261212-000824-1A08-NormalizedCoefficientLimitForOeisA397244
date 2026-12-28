import General
import Interior
namespace Hanna
open Finset

theorem single (n : ℕ) (hn : 1 ≤ n) : term n 1 = a n := by
  simp [term,base_term,show n ≠ 0 by omega]

theorem pair_eq (n : ℕ) :
    term n 2 = ∑ i ∈ Ico 1 n, a i * a (n-i) := by
  rw [convolution n 1 le_rfl]
  apply sum_congr rfl
  intro i hi
  rw [single _ (by have := mem_Ico.mp hi; omega)]

theorem pair_est {N n : ℕ} (h : Small N) (ht : n ≤ N) (hn : 20 ≤ n) :
    ∃ r : ℤ, 0 ≤ r ∧ r ≤ 40 * 4^(n-2) * ((n-2).factorial:ℤ)^2 ∧
      term n 2 = 2*a (n-1) + r := by
  let f := fun i => a i * a (n-i)
  let c : ℤ := 4*4^(n-2)
  have hc : 0 ≤ c := by unfold c; positivity
  have b : ∀ i ∈ Ico 2 (n-1), 0 ≤ f i ∧ f i ≤ c * (fk n i:ℤ) := by
    intro i hi
    obtain ⟨l,u⟩ := mem_Ico.mp hi
    obtain ⟨al,au⟩ := h i (by omega) (by omega)
    obtain ⟨bl,bu⟩ := h (n-i) (by omega) (by omega)
    refine ⟨mul_nonneg al bl,(mul_le_mul au bu bl (al.trans au)).trans_eq ?_⟩
    unfold c fk
    rw [Nat.cast_pow,Nat.cast_mul,show n-2 = i-1+(n-i-1) by omega,pow_add]
    ring
  refine ⟨∑ i ∈ Ico 2 (n-1), f i,sum_nonneg (fun i hi => (b i hi).1),?_,?_⟩
  · refine (sum_le_sum (fun i hi => (b i hi).2)).trans ?_
    rw [← mul_sum,← Nat.cast_sum]
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℤ) |>.mpr (binary_interior n hn)) hc).trans_eq ?_
    unfold c
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  · rw [pair_eq n]
    change (∑ i ∈ Ico 1 n, f i) = _
    have eq := sum_Ico_succ_top (f:=f) (show 1 ≤ n-1 by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at eq
    rw [eq,sum_eq_sum_Ico_succ_bot (show 1 < n-1 by omega)]
    unfold f
    rw [show n-(n-1) = 1 by omega,show a 1 = 1 by rw [a]]
    ring
end Hanna
