import Envelope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

namespace Hanna
open Filter Topology

theorem converges {d : ℕ → ℝ} (ini : Initial d) (step : Step d) :
    ∃ l : ℝ, 3/8 ≤ l ∧ Tendsto d atTop (𝓝 l) := by
  let v := fun n : ℕ => min (d (n+101)) (d (n+100))
  have ctl (n : ℕ) (hn : 101 ≤ n) :
      min (d (n-1)) (d (n-2)) ≤ d n ∧ d n ≤ d (n-1)+2/(n:ℝ) := by
    obtain ⟨r,hr,hu,eq⟩ := step n hn (fun i hi _ =>
      ⟨by linarith [(bounds ini step i hi).1],(bounds ini step i hi).2.1⟩)
    have hp : (101:ℝ) ≤ n := by exact_mod_cast hn
    have pn : (0:ℝ) < n := by linarith
    have pp : 0 < 2*(n:ℝ) := by positivity
    constructor
    · let m := min (d (n-1)) (d (n-2))
      have a : m ≤ d (n-1) := min_le_left _ _
      have b : m ≤ d (n-2) := min_le_right _ _
      have t : m-d (n-1) ≤ (d (n-2)-d (n-1))/(2*n) := by
        rw [le_div_iff₀ pp]
        nlinarith only [b,mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ 2*(n:ℝ)-1 by linarith)]
      change m ≤ d n
      linarith only [eq,t,hr]
    · have t : (d (n-2)-d (n-1))/(2*n) ≤ 1/(n:ℝ) := by
        rw [div_le_div_iff₀ pp pn]
        have a := (bounds ini step (n-2) (by omega)).2.1
        have b := (bounds ini step (n-1) (by omega)).1
        nlinarith
      have u : 60/(n:ℝ)^2 ≤ 1/n := by field_simp; linarith
      rw [show (2:ℝ)/n = 1/n + 1/n by ring]
      linarith only [eq,t,u,hu]
  have inc : Monotone v := by
    apply monotone_nat_of_le_succ
    intro n
    exact le_min (ctl (n+102) (by omega)).1 (min_le_left _ _)
  have bdd : BddAbove (Set.range v) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact (min_le_left _ _).trans (bounds ini step (n+101) (by omega)).2.1
  have hv := tendsto_atTop_ciSup inc bdd
  refine ⟨⨆ n, v n,?_,?_⟩
  · exact (le_min (bounds ini step 101 (by omega)).1
      (bounds ini step 100 (by omega)).1).trans (le_ciSup bdd 0)
  · have ht : Tendsto (fun n : ℕ => 2/((n+101 : ℕ):ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
        (tendsto_add_atTop_nat 101)))
    apply (tendsto_add_atTop_iff_nat 101).mp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hv
      (by simpa only [add_zero] using hv.add ht) (fun n => min_le_left _ _) ?_
    intro n
    change d (n+101) ≤ min (d (n+101)) (d (n+100))+2/((n+101:ℕ):ℝ)
    rw [← min_add_add_right]
    exact le_min (le_add_of_nonneg_right (by positivity)) (ctl (n+101) (by omega)).2
end Hanna
