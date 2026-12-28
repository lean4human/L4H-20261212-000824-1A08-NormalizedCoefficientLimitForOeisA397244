import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Hanna

def Step (d : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 101 ≤ n → (∀ i, 1 ≤ i → i < n → 0 ≤ d i ∧ d i ≤ 2) →
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 60 / (n:ℝ)^2 ∧
      d n = d (n-1) + (d (n-2)-d (n-1))/(2*(n:ℝ)) + r

def Initial (d : ℕ → ℝ) : Prop :=
  ∀ n, 1 ≤ n → n ≤ 100 → 3/8 ≤ d n ∧ d n ≤ 1

theorem bounds {d : ℕ → ℝ} (ini : Initial d) (step : Step d) (n : ℕ) (hn : 1 ≤ n) :
    3/8 ≤ d n ∧ d n ≤ 2 ∧ (99 ≤ n → d n ≤ 2-60/(n:ℝ)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n ≤ 100
    · obtain ⟨a,b⟩ := ini n hn e
      refine ⟨a,by linarith,fun h => b.trans ?_⟩
      have hh : (99:ℝ) ≤ n := by exact_mod_cast h
      have p : (0:ℝ) < n := by linarith
      rw [le_sub_comm, div_le_iff₀ p]
      linarith
    have h : (101:ℝ) ≤ n := by exact_mod_cast (show 101 ≤ n by omega)
    have pos : 0 < (n:ℝ)-1 := by linarith
    have pn : (0:ℝ) < n := by linarith
    have pb : 0 < 2*(n:ℝ) := by positivity
    obtain ⟨r,hr,ru,eq⟩ := step n (by omega) (fun i hi he =>
      ⟨by linarith [(ih i he hi).1],(ih i he hi).2.1⟩)
    obtain ⟨a,_,b⟩ := ih (n-1) (by omega) (by omega)
    obtain ⟨c,_,f⟩ := ih (n-2) (by omega) (by omega)
    specialize b (by omega)
    specialize f (by omega)
    rw [Nat.cast_sub (by omega),Nat.cast_one] at b
    rw [Nat.cast_sub (by omega),Nat.cast_ofNat] at f
    have g := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 60)
      (show 0 < (n:ℝ)-2 by linarith) (show (n:ℝ)-2 ≤ n-1 by linarith)
    have lower : 3/8-d (n-1) ≤ (d (n-2)-d (n-1))/(2*n) := by
      rw [le_div_iff₀ pb]
      nlinarith
    have upper : (d (n-2)-d (n-1))/(2*n) ≤ 2-60/((n:ℝ)-1)-d (n-1) := by
      rw [div_le_iff₀ pb]
      nlinarith only [mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ 2*(n:ℝ)-1 by linarith),f,g]
    have deficit : 60/(n:ℝ)^2 ≤ 60/((n:ℝ)-1)-60/n := by
      field_simp
      nlinarith
    have fin : d n ≤ 2-60/(n:ℝ) := by linarith only [eq,upper,ru,deficit]
    exact ⟨by linarith only [eq,lower,hr],fin.trans (sub_le_self _ (by positivity)),fun _ => fin⟩
end Hanna
