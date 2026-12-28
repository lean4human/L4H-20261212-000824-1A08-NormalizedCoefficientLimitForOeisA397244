import Recurrence
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Positivity

namespace Hanna
open PowerSeries Finset

theorem base_term (i : ℕ) : coeff i U = if i = 0 then 0 else a i := by
  by_cases e : i = 0
  · subst i
    simp [U,generatingSeries,a]
  · simp [U,coeff_one,e,generatingSeries]

theorem convolution (n k : ℕ) (hk : 1 ≤ k) :
    term n (k+1) = ∑ i ∈ Ico 1 n, a i * term (n-i) k := by
  unfold term
  rw [pow_succ', coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i U * coeff j (U ^ k)) n]
  symm
  apply sum_subset_zero_on_sdiff
  · intro i h
    simp only [mem_Ico] at h
    rw [mem_range]
    omega
  · intro i hi
    simp only [mem_sdiff,mem_range,mem_Ico] at hi
    rcases (show i = 0 ∨ i = n by omega) with e | e
    · simp [base_term,e]
    · subst i
      change coeff n U * term (n-n) k = 0
      rw [vanish (by omega),mul_zero]
  · intro i hi
    have a := (mem_Ico.mp hi).1
    rw [base_term,ite_eq_right (by omega)]

theorem weight_nonneg {n k : ℕ} (hl : 2 ≤ k) (hu : k ≤ n) : 0 ≤ weight n k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have h := weight_id (n:=n) (k:=j) (by omega)
  have ht : (1:ℤ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hn : (2:ℤ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  apply nonneg_of_mul_nonneg_left _ (show 0 < (j:ℤ)+1 by omega)
  rw [h]
  exact mul_nonneg (by nlinarith) (by positivity)

end Hanna
