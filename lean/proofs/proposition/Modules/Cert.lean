import FullStep
namespace Hanna
open Finset

def dot (f g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => dot f g j + f (j+1)*g (j+1)

theorem dot_sum (f g : ℕ → ℕ) (j : ℕ) :
    (dot f g j:ℤ) = ∑ i ∈ Ico 1 (j+1), (f i:ℤ) * (g i:ℤ) := by
  induction j with
  | zero => simp [dot]
  | succ j ih => rw [dot,Nat.cast_add,Nat.cast_mul,ih,sum_Ico_succ_top (show 1 ≤ j+1 by omega)]

def bin (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => bin n i * (n-i) / (i+1)

theorem bin_eq (n i : ℕ) : bin n i = n.choose i := by
  induction i with
  | zero => simp [bin]
  | succ i ih =>
    rw [bin,ih,← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega)]

def wt (n k : ℕ) := (2*n-1)*bin (2*n+1) k - 2*n*bin (2*n) k

theorem wt_eq (n k : ℕ) (hl : 2 ≤ k) (hu : k ≤ n) : (wt n k:ℤ) = weight n k := by
  have h := weight_nonneg hl hu
  unfold weight at *
  unfold wt
  rw [bin_eq,bin_eq]
  have h' : 2*n*(2*n).choose k ≤ (2*n-1)*(2*n+1).choose k := by
    rw [← Int.ofNat_le]
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2*n)]
    linarith
  rw [Nat.cast_sub h',Nat.cast_mul,Nat.cast_sub (by omega)]
  push_cast
  rfl

def Good (c : ℕ → ℕ → ℕ) (n : ℕ) := ∀ k, 1 ≤ k → k ≤ n → term n k = (c n k:ℤ)
def Valid (c : ℕ → ℕ → ℕ) (n : ℕ) :=
  (∀ k, 1 ≤ k → k < n →
    dot (fun i => c i 1) (fun i => c (n-i) k) (n-k) = c n (k+1)) ∧
  dot (fun i => wt n (i+1)) (fun i => c n (i+1)) (n-1) = c n 1

theorem cert_step (c : ℕ → ℕ → ℕ) (n : ℕ) (hn : 2 ≤ n)
    (h : ∀ j, 1 ≤ j → j < n → Good c j) (v : Valid c n) : Good c n := by
  have all : ∀ k, 2 ≤ k → k ≤ n → term n k = (c n k:ℤ) := by
    intro k kl ku
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [short_convolution n j (by omega) (by omega), ← v.1 j (by omega) (by omega),dot_sum]
    apply sum_congr rfl
    intro i hi
    obtain ⟨l,u⟩ := mem_Ico.mp hi
    rw [← single i l,h i l (by omega) 1 le_rfl l,h (n-i) (by omega) (by omega) j (by omega) (by omega)]
  intro k l u
  by_cases e : k = 1
  · subst k
    rw [single n (by omega),expansion n hn,← v.2,dot_sum,Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [← sum_Ico_add' (fun k => weight n k * term n k) 1 n 1]
    apply sum_congr rfl
    intro i hi
    obtain ⟨a,b⟩ := mem_Ico.mp hi
    rw [wt_eq n (i+1) (by omega) (by omega),all (i+1) (by omega) (by omega)]
  exact all k (by omega) u
end Hanna
namespace Hanna
def checkRange (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | j+1 => checkRange f j && f (j+1)
theorem check_spec (f : ℕ → Bool) (n : ℕ) (h : checkRange f n = true) :
    ∀ i, 1 ≤ i → i ≤ n → f i = true := by
  induction n with
  | zero => intros; omega
  | succ j ih =>
    rw [checkRange,Bool.and_eq_true] at h
    intro i l u
    by_cases e : i=j+1
    · exact e.symm ▸ h.2
    exact ih h.1 i l (by omega)

def checkRow (c : ℕ → ℕ → ℕ) (n : ℕ) : Bool :=
  checkRange (fun k => dot (fun i => c i 1) (fun i => c (n-i) k) (n-k) == c n (k+1)) (n-1)
  && (dot (fun i => wt n (i+1)) (fun i => c n (i+1)) (n-1) == c n 1)
  && (3*4^n*n.factorial^2 ≤ 32*c n 1)
  && (4*c n 1 ≤ 4^n*n.factorial^2)

theorem row_spec (c : ℕ → ℕ → ℕ) (n : ℕ) (hr : checkRow c n = true) :
    Valid c n ∧ 3*4^n*n.factorial^2 ≤ 32*c n 1 ∧ 4*c n 1 ≤ 4^n*n.factorial^2 := by
  simp only [checkRow,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hr
  obtain ⟨⟨⟨a,b⟩,d⟩,e⟩ := hr
  refine ⟨⟨?_,b⟩,d,e⟩
  intro k kl ku
  exact of_decide_eq_true (by simpa using check_spec _ _ a k kl (by omega))
end Hanna
