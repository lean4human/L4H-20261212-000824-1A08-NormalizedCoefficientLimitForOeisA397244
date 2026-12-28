import Mathlib.Algebra.BigOperators.Ring.Finset
import Factorials
namespace Hanna
open Nat Finset

theorem binary_interior (n : ℕ) (hn : 20 ≤ n) :
    (∑ i ∈ Ico 2 (n-1), fk n i) ≤ 10*((n-2).factorial)^2 := by
  have a : fk n 2 = 4*((n-2).factorial)^2 := by norm_num [fk,mul_pow]
  have b : fk n 3 = 36*((n-3).factorial)^2 := by norm_num [fk,mul_pow,show Nat.factorial 3 = 6 by decide]
  have t := split_ends n 2 (by omega)
  rw [show n-2+1=n-1 by omega,a] at t
  rw [t]
  have u := middle_est n 3
  rw [b] at u
  have w : (n-2).factorial = (n-2)*(n-3).factorial := by
    simpa only [show n-3+1=n-2 by omega] using Nat.factorial_succ (n-3)
  have v : (n-3+1-3)*36 ≤ 2*(n-2)^2 := by
    have f : (n-3+1-3) ≤ n-2 := by omega
    nlinarith [show 18 ≤ n-2 by omega]
  rw [w,mul_pow]
  nlinarith only [u, Nat.mul_le_mul_right (((n-3).factorial)^2) v]

theorem interior_bound {n : ℕ} (hn : 20 ≤ n) (f : ℕ → ℕ) (C : ℕ)
    (h : ∀ i ∈ Ico 2 (n-1), f i ≤ C * fk n i) :
    (∑ i ∈ Ico 2 (n-1), f i) ≤ C * (10*((n-2).factorial)^2) := by
  apply (sum_le_sum h).trans
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ (binary_interior n hn)

end Hanna
