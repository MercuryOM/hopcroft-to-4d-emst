import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace EM
abbrev V := ℝ × ℝ
abbrev Site := V × V
def dot (x y : V) := x.1*y.1+x.2*y.2
def sq (x : V) := dot x x
def q (x : V) : V := (x.1^2-x.2^2, 2*x.1*x.2)
def mul (a : ℝ) (x : V) : V := (a*x.1,a*x.2)
def D (x y : Site) := sq (x.1-y.1) + sq (x.2-y.2)
lemma pos (x : V) : 0 ≤ sq x := by unfold sq dot; nlinarith
lemma sqQ (x : V) : sq (q x) = sq x ^2 := by unfold sq dot q; ring
lemma sqMul (a : ℝ) (x : V) : sq (mul a x) = a^2 * sq x := by unfold sq dot mul; ring
lemma cs (x y : V) : dot x y ^2 ≤ sq x * sq y := by
  unfold sq dot
  nlinarith [sq_nonneg (x.1*y.2-x.2*y.1)]
lemma tri (x y : V) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : sq x ≤ a^2) (hy : sq y ≤ b^2) : sq (x-y) ≤ (a+b)^2 := by
  have h : dot x y ^2 ≤ (a*b)^2 := by
    rw [mul_pow]; exact (cs x y).trans (mul_le_mul hx hy (pos y) (sq_nonneg a))
  have k : -(a*b) ≤ dot x y := by nlinarith [mul_nonneg ha hb]
  have e : sq (x-y) = sq x + sq y - 2*dot x y := by
    simp only [sq,dot,Prod.fst_sub,Prod.snd_sub]; ring
  rw [e]; linarith

structure Line where
  A : V
  c : ℝ
  nz : 0 < sq A
def inc (p : V) (l : Line) := dot p l.A + l.c = 0
def score (p : V) (l : Line) := 2*(dot p l.A+l.c)^2 / sq l.A
def good (l : Line) := l.c^2 ≤ sq l.A
def foot (l : Line) := mul (l.c / sq l.A) l.A
def angle (l : Line) := mul (1 / sq l.A) (q l.A)
def h2 (l : Line) := l.c^2 / sq l.A
lemma angle_unit (l : Line) : sq (angle l) = 1 := by
  rw [angle,sqMul,sqQ]; have := l.nz; field_simp
lemma foot_sq (l : Line) : sq (foot l) = h2 l := by
  rw [foot,sqMul,h2]; have := l.nz; field_simp
lemma hbound {l : Line} (hl : good l) : h2 l ≤ 1 := (div_le_one l.nz).mpr hl
lemma score_pos (p : V) (l : Line) : 0 ≤ score p l :=
  div_nonneg (by positivity) l.nz.le
lemma score_zero (p : V) (l : Line) : score p l = 0 ↔ inc p l := by
  simp [score,inc,l.nz.ne']
lemma keep {p : V} {l : Line} (hp : sq p ≤ 1) (h : inc p l) : good l := by
  have e : l.c = -dot p l.A := by unfold inc at h; linarith
  unfold good; rw [e,neg_sq]
  exact (cs p l.A).trans ((mul_le_of_le_one_left l.nz.le hp))

def scaleP (s : ℝ) (p : V) := mul (1/s) p
def scaleL (s : ℝ) (l : Line) : Line := ⟨l.A,l.c/s,l.nz⟩
lemma scale_inc {s : ℝ} (hs : 0 < s) (p : V) (l : Line) :
    inc (scaleP s p) (scaleL s l) ↔ inc p l := by
  have e : dot (scaleP s p) (scaleL s l).A + (scaleL s l).c = (dot p l.A+l.c)/s := by
    simp only [scaleL,scaleP,mul,dot]; ring
  unfold inc; rw [e]; simp [hs.ne']
lemma disk {s : ℝ} {p : V} (hs : |p.1|+|p.2| < s) : sq (scaleP s p) ≤ 1 := by
  have h : 0 < s := lt_of_le_of_lt (by positivity) hs
  rw [scaleP,sqMul,div_pow,div_mul_eq_mul_div,one_pow,one_mul,div_le_one (by positivity)]
  unfold sq dot
  nlinarith [sq_abs p.1,sq_abs p.2,mul_nonneg (abs_nonneg p.1) (abs_nonneg p.2),
    mul_self_le_mul_self (by positivity : 0 ≤ |p.1|+|p.2|) hs.le]
end EM
