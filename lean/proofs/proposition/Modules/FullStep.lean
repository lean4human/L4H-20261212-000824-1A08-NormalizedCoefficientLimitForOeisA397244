import ScaleStep
namespace Hanna

theorem ternary_part {n : ℕ} (hn : 101 ≤ n) (h : Small n)
    (hd : 0 ≤ normalized (n-2) ∧ normalized (n-2) ≤ 2) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 16/(n:ℝ)^2 ∧
      part n 3 = normalized (n-2)/(2*(n:ℝ))+r := by
  obtain ⟨s,sl,su,se⟩ := triple_est h le_rfl (by omega)
  have x : (101:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := by linarith
  have q : 0 < (n:ℝ)-1 := by linarith
  have w : (weight n 3:ℝ)*3 = (4*(n:ℝ)-1)*n*(2*(n:ℝ)-1) := by
    exact_mod_cast weight_three n (by omega)
  have a : 0 ≤ (weight n 3:ℝ) := by
    exact_mod_cast weight_nonneg (by omega : 2 ≤ 3) (by omega : 3 ≤ n)
  have b : (weight n 3:ℝ) ≤ 3*(n:ℝ)^3 := by
    nlinarith [show 0 ≤ (n:ℝ)^3 by positivity]
  have u : (s:ℝ) ≤ 320*4^(n-3)*((n-3).factorial:ℝ)^2 := by exact_mod_cast su
  have l : 0 ≤ (s:ℝ) := by exact_mod_cast sl
  have t := scale_pos n
  let e := (10*(n:ℝ)-7)/(16*n*((n:ℝ)-1)^2)
  have el : 0 ≤ e := div_nonneg (by linarith) (by positivity)
  have eu : e ≤ 1/(n:ℝ)^2 := by
    unfold e
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show (10*(n:ℝ)-7)*n ≤ 16*((n:ℝ)-1)^2 by
      nlinarith) p.le]
  have er := mul_le_mul eu hd.2 hd.1 (by positivity)
  refine ⟨scale n * weight n 3 * s + e*normalized (n-2),
    add_nonneg (by positivity) (mul_nonneg el hd.1),?_,?_⟩
  · have v : scale n * weight n 3 * s ≤ 14/(n:ℝ)^2 := by
      refine (mul_le_mul (mul_le_mul_of_nonneg_left b t.le) u l (by positivity)).trans ?_
      rw [le_div_iff₀ (by positivity)]
      have c := scale_cancel (n-3)
      rw [show n-3=n-1-1-1 by omega] at c
      rw [prev (by omega : 1 ≤ n-1-1),prev (by omega : 1 ≤ n-1),prev (by omega : 1 ≤ n),
        show n-1-1-1=n-3 by omega,show n-1-1=n-2 by omega,Nat.cast_sub (by omega),
        Nat.cast_sub (by omega),Nat.cast_one,Nat.cast_ofNat] at c
      have z : 960*(n:ℝ)^3 ≤ 224*((n:ℝ)-1)^2*((n:ℝ)-2)^2 := by
        have y : 0 ≤ (n:ℝ)-101 := by linarith
        linarith only [y,sq_nonneg ((n:ℝ)-101),pow_nonneg y 3,pow_nonneg y 4]
      have f := mul_le_mul_of_nonneg_right z (show 0 ≤ scale n * (n:ℝ)^2 *
        4^(n-3)*((n-3).factorial:ℝ)^2 by positivity)
      linarith only [c,f]
    exact (add_le_add v er).trans_eq (by ring)
  · unfold part e
    rw [se,normalized_eq,show n-2=n-1-1 by omega,prev (by omega),prev (by omega),
      Nat.cast_sub (by omega),Nat.cast_one]
    push_cast
    have w' : (weight n 3:ℝ) = (4*(n:ℝ)-1)*n*(2*(n:ℝ)-1)/3 := by linarith
    rw [w']
    field_simp
    ring

theorem full_step : Step normalized := by
  intro n hn h
  have b := small_of_normalized n h
  obtain ⟨x,xl,xu,xe⟩ := decompose hn b
  obtain ⟨y,yl,yu,ye⟩ := binary_part hn b
  obtain ⟨z,zl,zu,ze⟩ := ternary_part hn b (h (n-2) (by omega) (by omega))
  refine ⟨x+y+z,by positivity,(add_le_add (add_le_add xu yu) zu).trans_eq (by ring),?_⟩
  rw [xe,ye,ze]
  ring
end Hanna
