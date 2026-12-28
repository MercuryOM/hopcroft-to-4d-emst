import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
noncomputable section
namespace EM
open Finset
abbrev GroupID := Fin 32
abbrev Slot := Fin 1024
abbrev Order := Equiv.Perm Slot
def grid : Slot ≃ GroupID × GroupID :=
  (Fintype.equivFinOfCardEq (by simp [GroupID])).symm
variable {α β : Type}
def bucket (s : Finset α) (i : GroupID) :=
  s.attach.filter (fun a => ((s.equivFin a).val % 32) = i.val)
open scoped Classical
def part (s : Finset α) (i : GroupID) := (bucket s i).image Subtype.val
lemma part_sub (s : Finset α) (i : GroupID) : part s i ⊆ s := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  exact y.property
lemma covers (s : Finset α) {x : α} (hx : x ∈ s) :
    ∃ i, x ∈ part s i := by
  let a : s := ⟨x,hx⟩
  refine ⟨⟨(s.equivFin a).val % 32,by omega⟩,mem_image.mpr ⟨a,?_,rfl⟩⟩
  exact mem_filter.mpr ⟨mem_attach _ _,rfl⟩
lemma upper (s : Finset α) (i : GroupID) : (part s i).card ≤ (s.card+31)/32 := by
  apply card_image_le.trans
  rw [← card_range ((s.card+31)/32)]
  apply card_le_card_of_injOn (fun a => (s.equivFin a).val / 32)
  · intro a _
    change _ ∈ range _
    rw [mem_range]; dsimp; omega
  · intro a ha b hb e
    have g := (mem_filter.mp (show a ∈ bucket s i from ha)).2
    have h := (mem_filter.mp (show b ∈ bucket s i from hb)).2
    apply s.equivFin.injective; apply Fin.ext
    dsimp at e; omega
lemma lower (s : Finset α) (i : GroupID) : s.card/32 ≤ (part s i).card := by
  rw [part,card_image_of_injective _ Subtype.val_injective,← card_range (s.card/32)]
  let g (k : ℕ) (h : k ∈ range (s.card/32)) : s :=
    s.equivFin.symm ⟨32*k+i.val,by rw [mem_range] at h; omega⟩
  rw [← card_attach (s := range (s.card/32))]
  apply card_le_card_of_injOn (fun k : ↥(range (s.card/32)) => g k k.property)
  · intro a _
    apply mem_filter.mpr
    refine ⟨mem_attach _ _,?_⟩
    simp only [g,Equiv.apply_symm_apply]; omega
  · intro a _ b _ e
    have h := congrArg (fun u => (s.equivFin u).val) e
    simp only [g,Equiv.apply_symm_apply] at h
    exact Subtype.ext (by omega)

abbrev Block (α β : Type) := Finset α × Finset β
def size (b : Block α β) := b.1.card + b.2.card
def pairs (b : Block α β) := b.1 ×ˢ b.2
def child (b : Block α β) (i : Slot) : Block α β :=
  (part b.1 (grid i).1,part b.2 (grid i).2)
def large (b : Block α β) := 32 ≤ b.1.card ∧ 32 ≤ b.2.card
lemma scan_work (b : Block α β) (h : ¬large b) : (pairs b).card ≤ 31 * size b := by
  rw [pairs,card_product,size]
  unfold large at h
  by_cases g : b.1.card < 32
  · exact (Nat.mul_le_mul_right _ (show b.1.card ≤ 31 by omega)).trans (by omega)
  · exact (Nat.mul_le_mul_left _ (show b.2.card ≤ 31 by omega)).trans (by omega)
lemma shrink_size {b : Block α β} (h : large b) (i : Slot) :
    size (child b i) ≤ size b / 16 ∧ size b / 16 < size b := by
  have a := upper b.1 (grid i).1
  have c := upper b.2 (grid i).2
  unfold large at h; unfold size child; dsimp; omega
lemma childNE {b : Block α β} (h : large b) (i : Slot) : (pairs (child b i)).Nonempty := by
  have a := lower b.1 (grid i).1
  have c := lower b.2 (grid i).2
  unfold large at h
  apply Nonempty.product <;> apply card_pos.mp <;> dsimp [child] <;> omega
lemma child_sub (b : Block α β) (i : Slot) : pairs (child b i) ⊆ pairs b := by
  intro x hx
  obtain ⟨u,v⟩ := mem_product.mp hx
  exact mem_product.mpr ⟨part_sub _ _ u,part_sub _ _ v⟩
lemma all_pairs (b : Block α β) (π : Order) {x : α × β} (hx : x ∈ pairs b) :
    ∃ i, x ∈ pairs (child b (π i)) := by
  obtain ⟨u,v⟩ := mem_product.mp hx
  obtain ⟨i,hi⟩ := covers _ u
  obtain ⟨j,hj⟩ := covers _ v
  use π.symm (grid.symm (i,j))
  simp only [pairs,child,Equiv.apply_symm_apply,mem_product]
  exact ⟨hi,hj⟩
end EM
