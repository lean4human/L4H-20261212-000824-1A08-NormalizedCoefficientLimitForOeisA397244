import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Hanna
open Nat Finset

theorem mono_choose {i j n : ℕ} (hi : i ≤ j) (hj : j ≤ n/2) :
    n.choose i ≤ n.choose j := by
  induction hi with
  | refl => exact le_rfl
  | @step j h ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem far {i n k : ℕ} (hl : k ≤ i) (hr : k ≤ n-i) (hi : i ≤ n) :
    i.factorial * (n-i).factorial ≤ k.factorial * (n-k).factorial := by
  have h : n.choose k ≤ n.choose i := by
    by_cases e : i ≤ n/2
    · exact mono_choose hl e
    rw [← Nat.choose_symm hi]
    exact mono_choose hr (by omega)
  apply le_of_mul_le_mul_left _ (Nat.choose_pos (show k ≤ n by omega))
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [← mul_assoc,← mul_assoc,Nat.choose_mul_factorial_mul_factorial hi,
    Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)]

def fk (n i : ℕ) := (i.factorial * (n-i).factorial)^2

theorem middle_est (n k : ℕ) :
    (∑ i ∈ Ico k (n-k+1), fk n i) ≤ (n-k+1-k)*fk n k := by
  have h : ∀ i ∈ Ico k (n-k+1), fk n i ≤ fk n k := by
    intro i hi
    simp only [mem_Ico] at hi
    exact Nat.pow_le_pow_left (far hi.1 (by omega) (by omega)) 2
  simpa only [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_id] using sum_le_sum h

theorem split_ends (n k : ℕ) (h : 2*k < n) :
    (∑ i ∈ Ico k (n-k+1), fk n i) =
    2*fk n k + ∑ i ∈ Ico (k+1) (n-(k+1)+1), fk n i := by
  have eq : fk n (n-k) = fk n k := by
    unfold fk
    rw [Nat.sub_sub_self (by omega),mul_comm]
  rw [sum_Ico_succ_top (by omega),sum_eq_sum_Ico_succ_bot (by omega : k < n-k),eq,
    show n-(k+1)+1=n-k by omega]
  omega

theorem two_est (n : ℕ) (hn : 2 ≤ n) :
    (∑ i ∈ Ico 1 n, fk n i) ≤ 3*((n-1).factorial)^2 := by
  have a : fk n 1 = ((n-1).factorial)^2 := by simp [fk]
  by_cases e : n = 2
  · subst n
    decide
  have t := split_ends n 1 (by omega)
  rw [show n-1+1=n by omega,a] at t
  rw [t]
  have u := middle_est n 2
  have v : fk n 2 = 4*((n-2).factorial)^2 := by norm_num [fk,mul_pow]
  rw [v] at u
  have w : (n-1).factorial = (n-1)*(n-2).factorial := by
    simpa only [show n-2+1=n-1 by omega] using Nat.factorial_succ (n-2)
  have b : (n-2+1-2)*4 ≤ (n-1)^2 := by
    have f : (n-2+1-2)+2=n-1 := by omega
    nlinarith
  rw [w,mul_pow]
  nlinarith only [u, Nat.mul_le_mul_right (((n-2).factorial)^2) b]
end Hanna
