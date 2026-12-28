import Gap
noncomputable section
namespace EM
lemma shrink_inj {r : ℝ} (hr : 0 < r) : Function.Injective (shrink r) := by
  intro x y h
  simpa [shrink,mul,Prod.mk.injEq,hr.ne',Prod.ext_iff] using h
lemma red_inj {p p' : V} {a b t : ℝ} (ht : 0 < t) (e : red t a p = red t b p') : a = b := by
  have h : p = p' := congrArg Prod.fst e
  subst p'
  have k := congrArg (fun z : Site => z.2.1) e
  simpa [red,tag,mul,ht.ne'] using k
lemma coeff_neg {t b : ℝ} {l : Line} (ht : 0 < t) (hs : t ≤ 1/16)
    (hb : label b) (hl : good l) : coeff t b l < -1 := by
  have h : (-1:ℝ)/(2*t) ≤ -8 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have k := pow_le_pow_left₀ ht.le hs 3
  unfold coeff
  linarith [mul_le_mul_of_nonneg_left (hbound hl) (show 0 ≤ 2*t by positivity),
    mul_le_mul_of_nonneg_left hb.2 (show 0 ≤ t^3 by positivity)]
lemma blue_inj {t a b : ℝ} {l l' : Line} (ht : 0 < t) (hs : t ≤ 1/16)
    (ha : label a) (hb : label b) (hl : good l) (hl' : good l')
    (e : blue t a l = blue t b l') : a = b := by
  have f := congrArg (fun z : Site => sq z.1) e
  have g := congrArg (fun z : Site => sq z.2) e
  simp only [blue,sqMul,foot_sq,angle_unit,mul_one] at f g
  have eqc : coeff t a l = coeff t b l' := by
    nlinarith [coeff_neg ht hs ha hl,coeff_neg ht hs hb hl']
  have eqh : h2 l = h2 l' := by linarith
  rw [coeff,coeff,eqh] at eqc
  exact mul_left_cancel₀ (pow_ne_zero 3 ht.ne') (add_left_cancel eqc)
lemma colors {p : V} {l : Line} {t a b : ℝ} (ht : 0 < t) (hs : t ≤ 1/16)
    (ha : label a) (hb : label b) (hp : sq p ≤ 1) (hl : good l) :
    red t a p ≠ blue t b l := by
  have small : sq (red t a p).2 ≤ (1/16 + 1/16:ℝ)^2 := by
    have e : (red t a p).2 = mul t (q p) - mul (-(t^3)) (tag a) := by
      ext <;> simp [red,mul,tag]
    rw [e]; apply tri _ _ (by norm_num) (by norm_num)
    · rw [sqMul,sqQ]
      exact (mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [pos p])).trans
        (pow_le_pow_left₀ ht.le hs _)
    · rw [sqMul,neg_sq]
      have h : sq (tag a) ≤ 1 := by unfold sq tag dot; nlinarith [ha.1,ha.2]
      exact (mul_le_of_le_one_right (sq_nonneg _) h).trans
        ((pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ ht.le hs 3) 2).trans (by norm_num))
  intro h
  rw [h,blue] at small
  simp only [sqMul,angle_unit] at small
  nlinarith [coeff_neg ht hs hb hl]
def rank {n : ℕ} (i : Fin n) := ((i.val : ℝ)+1) / ((n:ℝ)+1)
lemma rank_ok {n : ℕ} (i : Fin n) : label (rank i) := by
  unfold label rank
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (add_le_add_left (by exact_mod_cast i.isLt.le : (i.val:ℝ) ≤ n) _)⟩
lemma rank_inj {n : ℕ} : Function.Injective (@rank n) := by
  intro i j h
  simpa [rank,div_left_inj₀ (show (n:ℝ)+1 ≠ 0 by positivity),Fin.ext_iff] using h
end EM
