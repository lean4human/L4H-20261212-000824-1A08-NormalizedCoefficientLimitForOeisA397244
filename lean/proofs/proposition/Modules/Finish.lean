import Cert
namespace Hanna

theorem initial_proof (c : ℕ → ℕ → ℕ) (first : c 1 1 = 1)
    (valid : ∀ n, 2 ≤ n → n ≤ 100 → checkRow c n = true) : Initial normalized := by
  have g : ∀ n, 1 ≤ n → n ≤ 100 → Good c n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hl hu
      by_cases e : n = 1
      · subst n
        intro k kl ku
        rw [show k=1 by omega,single 1 le_rfl,first,a,Int.ofNat_one]
      exact cert_step c n (by omega) (fun j l u => ih j u l (by omega))
        (row_spec c n (valid n (by omega) hu)).1
  intro n hl hu
  by_cases e : n = 1
  · subst n
    norm_num [normalized,a]
  obtain ⟨l,u⟩ := (row_spec c n (valid n (by omega) hu)).2
  have a1 : a n = (c n 1:ℤ) := by rw [← single n hl,g n hl hu 1 le_rfl hl]
  have pl : 3*(4:ℝ)^n*(n.factorial:ℝ)^2 ≤ 32*(c n 1:ℝ) := by exact_mod_cast l
  have pu : 4*(c n 1:ℝ) ≤ (4:ℝ)^n*(n.factorial:ℝ)^2 := by exact_mod_cast u
  have f : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have p : 0 < (4:ℝ)^n*(n.factorial:ℝ)^2 := by positivity
  rw [normalized,a1,Int.cast_natCast,← mul_div_assoc,le_div_iff₀ p,div_le_iff₀ p]
  constructor <;> linarith
end Hanna
