import Limit
import Series
import Mathlib.Data.Nat.Factorial.Basic

namespace Hanna
open Filter Topology PowerSeries
noncomputable def normalized (n : ℕ) : ℝ :=
  4*((a n : ℝ)/(4^n * (n.factorial:ℝ)^2))

theorem reduce (ini : Initial normalized) (hs : Step normalized) :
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
        Filter.atTop (nhds L) := by
  obtain ⟨l, h, conv⟩ := converges ini hs
  obtain ⟨h0,h1,h2⟩ := generating_equation
  refine ⟨generatingSeries,h0,h1,h2,l/4,by linarith,?_⟩
  have hv := conv.div_const 4
  apply hv.congr'
  filter_upwards with n
  simp only [normalized,generatingSeries,coeff_mk]
  ring

end Hanna
