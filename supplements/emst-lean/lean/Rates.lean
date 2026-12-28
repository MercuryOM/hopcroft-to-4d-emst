import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
noncomputable section
namespace EM
open Filter Finset
def peak (T : ℕ → ℝ) (n : ℕ) := (range (n+1)).sup' (by simp) T
lemma peak_le {T : ℕ → ℝ} {n : ℕ} {b : ℝ} (h : ∀ i ≤ n, T i ≤ b) :
    peak T n ≤ b := by
  apply sup'_le; intro i hi; apply h; simpa using hi
lemma le_peak {T : ℕ → ℝ} {n i : ℕ} (hi : i ≤ n) : T i ≤ peak T n :=
  le_sup' _ (mem_range.mpr (by omega))
def Big (f g : ℕ → ℝ) := ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, f n ≤ c * g n
def Little (f g : ℕ → ℝ) := ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, f n ≤ e * g n
def rate (a c : ℝ) (n : ℕ) := (n:ℝ)^a * Real.log (2*n:ℝ)^c
def factor (a c : ℝ) (n : ℕ) := (n:ℝ)^(a-1) * Real.log (2*n:ℝ)^c
lemma factor_pos {n : ℕ} (hn : 1 ≤ n) (a c : ℝ) : 0 < factor a c n := by
  have u : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos
    (Real.log_pos (by linarith)) _)
lemma factor_mono {n m : ℕ} (hm : 1 ≤ m) (h : m ≤ n) {a c : ℝ} (ha : 1 ≤ a) (hc : 0 ≤ c) :
    factor a c m ≤ factor a c n := by
  have u : (1:ℝ) ≤ m := by exact_mod_cast hm
  have v : (m:ℝ) ≤ n := by exact_mod_cast h
  exact mul_le_mul (Real.rpow_le_rpow (by positivity) v (by linarith))
    (Real.rpow_le_rpow (Real.log_nonneg (by linarith)) (Real.log_le_log
      (by linarith) (by linarith)) hc)
    (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _) (Real.rpow_nonneg (by positivity) _)
lemma rate_eq {n : ℕ} (hn : 1 ≤ n) (a c : ℝ) : rate a c n = n * factor a c n := by
  have u : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := Real.rpow_add u 1 (a-1)
  rw [show 1+(a-1) = a by ring,Real.rpow_one] at h
  rw [rate,h,factor,mul_assoc]

def Recurrence (S T : ℕ → ℝ) (R : ℝ) :=
  ∀ n, 64 ≤ n → S n ≤ R*n + 1024*peak T (n/16) + 8*S (n/16)
theorem absorb {S T : ℕ → ℝ} {R a c e : ℝ} (recur : Recurrence S T R)
    (ha : 1 ≤ a) (hc : 0 ≤ c) (he : 0 < e)
    (h : ∀ᶠ n in atTop, T n ≤ e * rate a c n) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → S n ≤ B*n + 2048*e*rate a c n := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  let M := |peak T k|
  let B := 1 + |peak S 64| + 2*|R| + 2048*M
  have hm : 0 ≤ M := abs_nonneg _
  have hb : 0 < B := by unfold B; positivity
  refine ⟨B,hb,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have u : (1:ℝ) ≤ n := by exact_mod_cast hn
    have v := factor_pos hn a c
    have w : 0 < rate a c n := by rw [rate_eq hn]; positivity
    by_cases large : 64 ≤ n
    · let m := n/16
      have p : 1 ≤ m := by dsimp [m]; omega
      have l : 16*m ≤ n := by dsimp [m]; omega
      have l' : 16*(m:ℝ) ≤ n := by exact_mod_cast l
      have s : 16 * rate a c m ≤ rate a c n := by
        rw [rate_eq p,rate_eq hn,← mul_assoc]
        exact mul_le_mul l' (factor_mono p (by omega) ha hc) (factor_pos p a c).le (by positivity)
      have g : peak T m ≤ M + e * rate a c n := by
        apply peak_le; intro i hi
        by_cases z : i ≤ k
        · exact (le_peak z).trans ((le_abs_self _).trans (le_add_of_nonneg_right (by positivity)))
        · have p' : 1 ≤ i := by omega
          apply (hk i (by omega)).trans
          apply le_add_of_nonneg_of_le hm
          apply mul_le_mul_of_nonneg_left _ he.le
          rw [rate_eq p',rate_eq hn]
          exact mul_le_mul (by exact_mod_cast (show i ≤ n by omega))
            (factor_mono p' (by omega) ha hc) (factor_pos p' a c).le (by positivity)
      have b : R*n + 1024*M ≤ B*n/2 := by
        have r := mul_le_mul_of_nonneg_right (le_abs_self R) (Nat.cast_nonneg (α := ℝ) n)
        have z := mul_le_mul_of_nonneg_left u hm
        unfold B
        linarith [mul_nonneg (abs_nonneg (peak S 64)) (Nat.cast_nonneg (α := ℝ) n)]
      have y := ih m (by omega) p
      have f : S n ≤ R*n + 1024*peak T m + 8*S m := recur n large
      linarith only [f,g,y,b,mul_le_mul_of_nonneg_left l' hb.le,mul_le_mul_of_nonneg_left s he.le]
    · have g : S n ≤ B := by
        have t : S n ≤ peak S 64 := le_peak (by omega)
        unfold B; linarith [le_abs_self (peak S 64),abs_nonneg R]
      exact g.trans ((le_mul_of_one_le_right hb.le u).trans (le_add_of_nonneg_right (by positivity)))

theorem transfer_big {S T : ℕ → ℝ} {R a c : ℝ} (recur : Recurrence S T R)
    (ha : 1 ≤ a) (hc : 0 ≤ c) (h : Big T (rate a c)) : Big S (rate a c) := by
  obtain ⟨e,he,g⟩ := h
  obtain ⟨B,hb,b⟩ := absorb recur ha hc he g
  have p := factor_pos (n := 1) le_rfl a c
  refine ⟨B / factor a c 1 + 2048*e, by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  apply (b n hn).trans
  rw [add_mul, rate_eq hn]
  apply add_le_add _ le_rfl
  rw [mul_comm (n:ℝ),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (div_mul_cancel₀ B p.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left (factor_mono le_rfl hn ha hc) (by positivity))

theorem transfer_little {S T : ℕ → ℝ} {R a : ℝ} (recur : Recurrence S T R)
    (ha : 1 < a) (h : Little T (fun n : ℕ => (n:ℝ)^a)) : Little S (fun n : ℕ => (n:ℝ)^a) := by
  intro e he
  have k : rate a 0 = fun n : ℕ => (n:ℝ)^a := by funext; simp [rate]
  have g := h (e/4096) (by positivity)
  rw [← k] at g
  obtain ⟨B,hb,b⟩ := absorb recur ha.le le_rfl (show 0 < e/4096 by positivity) g
  have lim : Tendsto (fun n : ℕ => (n:ℝ)^(a-1)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < a-1)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,lim.eventually (eventually_ge_atTop (2*B/e))] with n hn u
  have f : 2*B ≤ e * factor a 0 n := by
    simp only [factor,Real.rpow_zero,mul_one]
    rw [mul_comm e]; exact (div_le_iff₀ he).mp u
  have t := mul_le_mul_of_nonneg_right f (Nat.cast_nonneg (α := ℝ) n)
  have j := b n hn
  have eq := rate_eq hn a 0
  rw [k] at j eq
  dsimp only at eq j ⊢
  rw [eq] at j ⊢
  linarith
end EM
