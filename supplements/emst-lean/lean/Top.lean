import Solve
noncomputable section
namespace EM
open Finset
open scoped Classical
variable {n m : ℕ} (P : Fin n → V) (A : Fin m → Line)
def magn (i : Fin n) := |(P i).1| + |(P i).2|
def scale := 1 + (insert 0 (univ.image (magn P))).sup' (insert_nonempty ..) id
lemma scale_pos : 0 < scale P := by
  have h := le_sup' (s := insert 0 (univ.image (magn P))) id (mem_insert_self ..)
  unfold scale; simp only [id] at h; linarith
lemma scale_bound (i : Fin n) : magn P i < scale P := by
  have h := le_sup' (s := insert 0 (univ.image (magn P))) id
    (mem_insert_of_mem (mem_image_of_mem (magn P) (mem_univ i)))
  unfold scale; simp only [id] at h; linarith
abbrev Kept := {j : Fin m // good (scaleL (scale P) (A j))}
def prepare : Data (Fin n) (Kept P A) where
  p i := scaleP (scale P) (P i)
  l j := scaleL (scale P) (A j)
  a i := rank (finSumFinEquiv (Sum.inl (β := Fin m) i))
  b j := rank (finSumFinEquiv (Sum.inr (α := Fin n) j.val))
  hp i := disk (scale_bound P i)
  hl j := j.property
  ha _ := rank_ok _
  hb _ := rank_ok _
  ia := fun _ _ e => Sum.inl.inj (finSumFinEquiv.injective (rank_inj e))
  ib := fun _ _ e => Subtype.ext (Sum.inr.inj (finSumFinEquiv.injective (rank_inj e)))
def rootBlock : Block (Fin n) (Kept P A) := (univ,univ)
lemma root_size : size (rootBlock P A) ≤ n + m := by
  simp only [size,rootBlock,card_univ,Fintype.card_fin]
  exact Nat.add_le_add_left (Fintype.card_subtype_le _ |>.trans (Fintype.card_fin m).le) _
def Correct : Option (Fin n × Fin m) → Prop
  | none => ∀ i j, ¬inc (P i) (A j)
  | some z => inc (P z.1) (A z.2)
def decode : Result (prepare P A) (rootBlock P A) → Option (Fin n × Fin m)
  | .bound .. => none
  | .witness z _ _ => some (z.1,z.2.val)
theorem decode_ok (r : Result (prepare P A) (rootBlock P A)) : Correct P A (decode P A r) := by
  cases r with
  | witness z _ zero =>
    exact (scale_inc (scale_pos P) _ _).mp ((score_zero _ _).mp zero)
  | bound L lo _ safe =>
    intro i j onLine
    have h := (scale_inc (scale_pos P) _ _).mpr onLine
    let k : Kept P A := ⟨j,keep (disk (scale_bound P i)) h⟩
    have e : val (prepare P A) (i,k) = 0 := (score_zero _ _).mpr h
    have b := safe (i,k) (mem_product.mpr ⟨mem_univ _,mem_univ _⟩)
    exact (not_lt.mpr (b.trans e.le)) lo

def hopcroft (o : Oracle) (shuffle : Block (Fin n) (Kept P A) → Order) :=
  decode P A (solve (prepare P A) o shuffle (rootBlock P A))
theorem reduction (o : Oracle) (shuffle : Block (Fin n) (Kept P A) → Order) :
    Correct P A (hopcroft P A o shuffle) := decode_ok P A _
theorem iff_found (o : Oracle) (shuffle : Block (Fin n) (Kept P A) → Order) :
    (∃ z, hopcroft P A o shuffle = some z) ↔ ∃ i j, inc (P i) (A j) := by
  have h := reduction P A o shuffle
  generalize hopcroft P A o shuffle = ans at *
  cases ans with
  | none =>
    simp_all [Correct]
  | some z =>
    simp_all [Correct]
    exact ⟨_,_,h⟩
end EM
