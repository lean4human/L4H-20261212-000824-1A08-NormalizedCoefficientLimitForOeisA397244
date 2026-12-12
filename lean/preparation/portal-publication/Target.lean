import Mathlib

def wishpool_target_prop : Prop :=
  ∃ A : PowerSeries ℤ,
    PowerSeries.coeff 0 A = 1 ∧
    PowerSeries.coeff 1 A = 1 ∧
    (∀ n : ℕ, 1 < n →
      (2 * (n : ℤ)) * PowerSeries.coeff n (A ^ (2 * n)) =
        (2 * (n : ℤ) - 1) * PowerSeries.coeff n (A ^ (2 * n + 1))) ∧
    ∃ L : ℝ, L ≠ 0 ∧
      Filter.Tendsto
        (fun n : ℕ =>
          (↑(PowerSeries.coeff n A) : ℝ) / ((4 : ℝ) ^ n * (↑(Nat.factorial n) : ℝ) ^ 2))
        Filter.atTop (nhds L)
