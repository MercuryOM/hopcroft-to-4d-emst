import Lift
import Mathlib.Tactic.LinearCombination
noncomputable section
namespace EM
def tag (x : ℝ) : V := (x,0)
def coeff (t b : ℝ) (l : Line) := -1/(2*t)+2*t*h2 l+t^3*b
def red (t a : ℝ) (p : V) : Site := (p,mul t (q p) + mul (t^3) (tag a))
def blue (t b : ℝ) (l : Line) : Site := (mul (-2) (foot l),mul (coeff t b l) (angle l))
def radius (t L : ℝ) := 1/(2*t)+t*L/2
def shrink (r : ℝ) (x : Site) : Site := (mul (1/r) x.1,mul (1/r) x.2)
def diff (a b : ℝ) (l : Line) := tag a - mul b (angle l)
def err (t a b : ℝ) (p : V) (l : Line) :=
  (q p - mul (2*h2 l) (angle l)) - mul (-t^2) (diff a b l)
lemma cancel (p : V) (l : Line) :
    sq (p - mul (-2) (foot l)) + dot (q p) (angle l) - 2*h2 l = score p l := by
  have := l.nz
  simp only [score,angle,foot,h2,mul,Prod.fst_sub,Prod.snd_sub,q,sq,dot] at *
  generalize hz : l.A.1*l.A.1+l.A.2*l.A.2 = z at *
  field_simp
  rw [← hz]
  ring
lemma expand (v w : V) {t : ℝ} (ht : 0 < t) (hu : sq v = 1) :
    sq (mul (1/(2*t)) v + mul t w) =
      1/(4*t^2) + dot w v + t^2*sq w := by
  conv_rhs => lhs; lhs; rw [← hu]
  simp only [mul,sq,dot,Prod.fst_add,Prod.snd_add]
  field_simp
  ring
lemma identity (p : V) (l : Line) (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    D (red t a p) (blue t b l) - 1/(4*t^2) =
      score p l + t^2*(dot (diff a b l) (angle l) + sq (err t a b p l)) := by
  have e : (red t a p).2 - (blue t b l).2 =
      mul (1/(2*t)) (angle l) + mul t (err t a b p l) := by
    ext <;> simp only [red,blue,coeff,err,diff,mul,Prod.fst_sub,Prod.snd_sub,
      Prod.fst_add,Prod.snd_add] <;> ring
  have u : dot (err t a b p l) (angle l) =
      dot (q p) (angle l) - 2*h2 l + t^2 * dot (diff a b l) (angle l) := by
    have h := angle_unit l
    simp only [err,sq,dot,mul,Prod.fst_sub,Prod.snd_sub] at *
    linear_combination -2*h2 l * h
  rw [D,e,expand _ _ ht (angle_unit l),u,← cancel]
  simp only [red,blue]; ring

def label (x : ℝ) := 0 ≤ x ∧ x ≤ 1
lemma estimates {p : V} {l : Line} {a b t : ℝ} (hp : sq p ≤ 1)
    (hl : good l) (ha : label a) (hb : label b) (ht : t^2 ≤ 1/256) :
    -2 ≤ dot (diff a b l) (angle l) + sq (err t a b p l) ∧
    dot (diff a b l) (angle l) + sq (err t a b p l) ≤ 12 := by
  have hd : sq (diff a b l) ≤ (1+1:ℝ)^2 := by
    apply tri _ _ (by norm_num) (by norm_num)
    · unfold sq dot tag; nlinarith [ha.1,ha.2]
    · rw [sqMul,angle_unit]; nlinarith [hb.1,hb.2]
  have hu := cs (diff a b l) (angle l)
  rw [angle_unit,mul_one] at hu
  have he : sq (err t a b p l) ≤ (1+2+1/128:ℝ)^2 := by
    apply tri _ _ (by norm_num) (by norm_num)
    · apply tri _ _ (by norm_num) (by norm_num)
      · rw [sqQ]; nlinarith [pos p]
      · rw [sqMul,angle_unit]
        have g := pos (foot l); rw [foot_sq] at g
        nlinarith [hbound hl]
    · rw [sqMul,neg_sq]
      exact (mul_le_mul (pow_le_pow_left₀ (sq_nonneg t) ht 2) hd (pos _) (by positivity)).trans
        (by norm_num)
  constructor <;> nlinarith [pos (err t a b p l)]
lemma radius_pos {L t : ℝ} (h : 0 < L) (ht : 0 < t) : 0 < radius t L := by
  unfold radius; positivity
lemma scaledD (x y : Site) {r : ℝ} (hr : 0 < r) :
    D (shrink r x) (shrink r y) = D x y / r^2 := by
  simp only [shrink,D,mul,sq,dot,Prod.fst_sub,Prod.snd_sub]; field_simp
lemma gap {p : V} {l : Line} {a b L t : ℝ} (hp : sq p ≤ 1) (hl : good l)
    (ha : label a) (hb : label b) (hL : 0 < L) (h1 : L ≤ 1)
    (ht : 0 < t) (hs : t ≤ L/16) :
    let d := D (shrink (radius t L) (red t a p)) (shrink (radius t L) (blue t b l))
    (d ≤ 1 → score p l < L) ∧ (1 ≤ d → L/4 < score p l) := by
  have r := radius_pos hL ht
  have u : t^2 ≤ L/256 := by nlinarith
  have e := estimates hp hl ha hb (show t^2 ≤ 1/256 by linarith)
  have w := identity p l a b ht
  have k : radius t L ^2 = 1/(4*t^2)+L/2+t^2*L^2/4 := by
    unfold radius; field_simp; ring
  dsimp only
  rw [scaledD _ _ r,div_le_one (by positivity), one_le_div (by positivity), k]
  have bnd := mul_le_mul_of_nonneg_left (show L^2 ≤ 1 by nlinarith) (sq_nonneg t)
  constructor
  · intro h; linarith [mul_le_mul_of_nonneg_left e.1 (sq_nonneg t)]
  · intro h; nlinarith only [h,w,u,hL,mul_le_mul_of_nonneg_left e.2 (sq_nonneg t),
      mul_nonneg (sq_nonneg t) (sq_nonneg L)]
end EM
