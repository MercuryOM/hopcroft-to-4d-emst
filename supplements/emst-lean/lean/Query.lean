import Partition
import Distinct
import TreeCut
import Mathlib.Data.Fintype.Sum
noncomputable section
namespace EM
open Finset
open scoped Classical
structure Oracle where
  get : ∀ {X : Type} [Fintype X] (s : X → Site), Function.Injective s → Nonempty X →
    {E : Edges X // optimal s E}
structure Data (α β : Type) where
  p : α → V
  l : β → Line
  a : α → ℝ
  b : β → ℝ
  hp : ∀ i, sq (p i) ≤ 1
  hl : ∀ j, good (l j)
  ha : ∀ i, label (a i)
  hb : ∀ j, label (b j)
  ia : Function.Injective a
  ib : Function.Injective b

variable {α β : Type}
def val (d : Data α β) (z : α × β) := score (d.p z.1) (d.l z.2)
abbrev Vert (C : Block α β) := ↥C.1 ⊕ ↥C.2
def site (d : Data α β) (C : Block α β) (L : ℝ) : Vert C → Site
  | .inl i => shrink (radius (L/16) L) (red (L/16) (d.a i) (d.p i))
  | .inr j => shrink (radius (L/16) L) (blue (L/16) (d.b j) (d.l j))
lemma distinct (d : Data α β) (C : Block α β) {L : ℝ} (lo : 0 < L) (hi : L ≤ 1) :
    Function.Injective (site d C L) := by
  have ht : 0 < L/16 := by positivity
  have hs : L/16 ≤ 1/16 := by linarith
  have inj := shrink_inj (radius_pos lo ht)
  intro x y h
  cases x with
  | inl i =>
    cases y with
    | inl j => exact congrArg Sum.inl (Subtype.ext (d.ia (red_inj ht (inj h))))
    | inr j => exact False.elim (colors ht hs (d.ha i) (d.hb j) (d.hp i) (d.hl j) (inj h))
  | inr i =>
    cases y with
    | inr j => exact congrArg Sum.inr (Subtype.ext (d.ib (blue_inj ht hs (d.hb i)
        (d.hb j) (d.hl i) (d.hl j) (inj h))))
    | inl j => exact False.elim (colors ht hs (d.ha j) (d.hb i) (d.hp j) (d.hl i) (inj h.symm))
def color {C : Block α β} : Vert C → Prop
  | .inl _ => True
  | .inr _ => False
def scanTree (C : Block α β) (s : Vert C → Site) (E : Edges (Vert C)) : Prop :=
  ∃ f ∈ E, color (C := C) f.1 ≠ color (C := C) f.2 ∧ D (s f.1) (s f.2) ≤ 1
lemma dsymm (x y : Site) : D x y = D y x := by
  simp only [D,sq,dot,Prod.fst_sub,Prod.snd_sub]; ring
def Answer (d : Data α β) (C : Block α β) (L : ℝ) (hit : Prop) :=
  (hit → ∃ z ∈ pairs C, val d z < L) ∧ (¬hit → ∀ z ∈ pairs C, L/4 < val d z)
theorem scan_ok (d : Data α β) (C : Block α β) {L : ℝ} (lo : 0 < L) (hi : L ≤ 1)
    {E : Edges (Vert C)} (opt : optimal (site d C L) E) :
    Answer d C L (scanTree C (site d C L) E) := by
  let s := site d C L
  have gg (i : ↥C.1) (j : ↥C.2) := gap (d.hp i) (d.hl j) (d.ha i) (d.hb j)
    lo hi (show 0 < L/16 by positivity) le_rfl
  have found (i : ↥C.1) (j : ↥C.2) (h : D (s (.inl i)) (s (.inr j)) ≤ 1) :
      ∃ z ∈ pairs C, val d z < L :=
    ⟨(i.val,j.val),mem_product.mpr ⟨i.property,j.property⟩,(gg i j).1 h⟩
  constructor
  · rintro ⟨⟨x,y⟩,hf,hc,h⟩
    cases x <;> cases y <;> simp only [color,ne_eq,not_true_eq_false] at hc
    · rename_i i j; exact found i j h
    · rename_i j i; rw [dsymm] at h; exact found i j h
  · intro miss z hz
    obtain ⟨u,v⟩ := mem_product.mp hz
    let i : ↥C.1 := ⟨z.1,u⟩
    let j : ↥C.2 := ⟨z.2,v⟩
    obtain ⟨f,hf,hc,le⟩ := any_tree opt (color (C := C)) (.inl i) (.inr j) (by simp [color])
    apply (gg i j).2
    exact le_of_not_ge (fun h => miss ⟨f,hf,hc,le.trans h⟩)
def query (o : Oracle) (d : Data α β) (C : Block α β) (ne : (pairs C).Nonempty)
    (L : ℝ) (lo : 0 < L) (hi : L ≤ 1) : {hit : Prop // Answer d C L hit} := by
  have nx : Nonempty (Vert C) := by
    obtain ⟨z,hz⟩ := ne
    exact ⟨.inl ⟨z.1,(mem_product.mp hz).1⟩⟩
  let e := o.get _ (distinct d C lo hi) nx
  exact ⟨_,scan_ok d C lo hi e.property⟩
lemma query_size (C : Block α β) : Fintype.card (Vert C) = size C := by
  simp [Vert,size]
end EM
