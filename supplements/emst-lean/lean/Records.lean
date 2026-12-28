import Solve
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
noncomputable section
namespace EM
open Finset
open scoped Classical

def H (n : ℕ) := ∑ j ∈ range n, 1 / ((j:ℝ)+1)
lemma stretch (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    H (a*(b+1)) ≤ H (a*b) + 1/(b:ℝ) := by
  rw [Nat.mul_succ,H,H,sum_range_add]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _i ∈ range a, 1/((a:ℝ)*(b:ℝ)) := by
      apply sum_le_sum; intro i _
      apply one_div_le_one_div_of_le (by positivity)
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; field_simp
lemma hdouble (a : ℕ) (ha : 0 < a) : H (a*16) ≤ H (a*8) + 3/4 := by
  linarith [stretch a 8 ha (by decide),
    stretch a 9 ha (by decide),
    stretch a 10 ha (by decide),
    stretch a 11 ha (by decide),
    stretch a 12 ha (by decide),
    stretch a 13 ha (by decide),
    stretch a 14 ha (by decide),
    stretch a 15 ha (by decide)]
set_option maxRecDepth 32768 in
lemma harmonic_lt : H 1024 < 8 := by
  have h : H 8 < 11/4 := by norm_num [H,sum_range_succ]
  have g (a : ℕ) (ha : 0 < a) := hdouble a ha
  norm_num at h
  have g1 := g 1 (by decide)
  norm_num at g1
  have g2 := g 2 (by decide)
  norm_num at g2
  have g4 := g 4 (by decide)
  norm_num at g4
  have g8 := g 8 (by decide)
  norm_num at g8
  have g16 := g 16 (by decide)
  norm_num at g16
  have g32 := g 32 (by decide)
  norm_num at g32
  have g64 := g 64 (by decide)
  norm_num at g64
  generalize H 1024 = a at g64 ⊢
  exact lt_of_le_of_lt g64 (by
    have chain {x y z : ℝ} (e : x ≤ y + 3/4) (f : y < z) : x < z + 3/4 :=
      lt_of_le_of_lt e (add_lt_add_left f _)
    have f := add_lt_add_left (chain g32 (chain g16 (chain g8 (chain g4
        (chain g2 (chain g1 h)))))) (3/4:ℝ)
    exact lt_of_lt_of_le f (by norm_num))

variable {n : ℕ}
abbrev PermN (n : ℕ) := Equiv.Perm (Fin n)
def countWin (v : Fin n → ℝ) (π : PermN n) (j k : Fin n) : ℝ :=
  if ∀ i ≤ j, i ≠ k → v (π k) < v (π i) then 1 else 0
lemma uniqueWin (v : Fin n → ℝ) (π : PermN n) (j : Fin n) :
    ∑ k ∈ Iic j, countWin v π j k ≤ 1 := by
  by_cases h : ∃ k ≤ j, ∀ i ≤ j, i ≠ k → v (π k) < v (π i)
  · obtain ⟨k,hk,g⟩ := h
    rw [sum_eq_single_of_mem k (mem_Iic.mpr hk)]
    · rw [countWin,ite_eq_left g]
    · intro i hi ne
      apply ite_eq_right
      intro b
      exact (g i (mem_Iic.mp hi) ne).not_ge (b k hk ne.symm).le
  · push Not at h
    rw [sum_eq_zero]
    · norm_num
    · intro k hk
      apply ite_eq_right
      obtain ⟨i,hi,ne,e⟩ := h k (mem_Iic.mp hk)
      exact fun g => (g i hi ne).not_ge e
def swapOrder (j k : Fin n) : PermN n ≃ PermN n where
  toFun π := (Equiv.swap j k).trans π
  invFun π := (Equiv.swap j k).trans π
  left_inv π := by ext; simp
  right_inv π := by ext; simp
lemma sameWin (v : Fin n → ℝ) (π : PermN n) (j k : Fin n) (hk : k ≤ j) :
    countWin v π j k = if record v (swapOrder j k π) j then 1 else 0 := by
  have e : (∀ i ≤ j, i ≠ k → v (π k) < v (π i)) ↔ record v (swapOrder j k π) j := by
    simp only [record,swapOrder,Equiv.coe_fn_mk,Equiv.trans_apply,Equiv.swap_apply_left]
    constructor
    · intro h i hi
      apply h
      · by_cases g : i = k
        · subst i; simp
        · rw [Equiv.swap_apply_of_ne_of_ne hi.ne g]; exact hi.le
      · intro g
        have t := (Equiv.swap j k).injective (g.trans (Equiv.swap_apply_left j k).symm)
        exact hi.ne t
    · intro h i hi ne
      by_cases g : i = j
      · subst i
        simpa using h k (lt_of_le_of_ne hk ne.symm)
      · simpa [Equiv.swap_apply_of_ne_of_ne g ne] using h i (lt_of_le_of_ne hi g)
  simp only [countWin,e]
theorem record_bound (v : Fin n → ℝ) (j : Fin n) :
    (∑ π : PermN n, if record v π j then (1:ℝ) else 0) ≤
      (Fintype.card (PermN n) : ℝ) * (1/((j.val:ℝ)+1)) := by
  have h := sum_le_sum (s := univ) (fun π _ => uniqueWin v π j)
  rw [sum_comm] at h
  have e (k) (hk : k ∈ Iic j) : (∑ π, countWin v π j k) =
      ∑ π : PermN n, if record v π j then (1:ℝ) else 0 :=
    Fintype.sum_equiv (swapOrder j k) _ _ (fun π => sameWin v π j k (mem_Iic.mp hk))
  rw [sum_congr rfl e,sum_const,sum_const,card_univ,Fin.card_Iic] at h
  simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_one] at h
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
  exact h
end EM
