import Query
import Mathlib.Data.Fintype.Powerset
noncomputable section
namespace EM
open Finset
open scoped Classical
variable {X : Type} [Fintype X]
lemma exists_optimal (s : X → Site) : ∃ E, optimal s E := by
  let all := univ.filter (fun E : Edges X => tree E)
  have g : spans (univ : Edges X) := fun _ h x y => h (x,y) (mem_univ _)
  obtain ⟨E,_,he⟩ := prune g
  have ne : all.Nonempty := ⟨E,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  obtain ⟨F,hf,t⟩ := exists_min_image all (fun G => ∑ f ∈ G, len s f) ne
  exact ⟨F,(mem_filter.mp hf).2,fun G hg => t G (mem_filter.mpr ⟨mem_univ _,hg⟩)⟩
theorem oracle_consistent : Nonempty Oracle :=
  ⟨⟨fun {_} [_] s _ _ => ⟨_,Classical.choose_spec (exists_optimal s)⟩⟩⟩

omit [Fintype X] in
lemma isolate {E : Edges X} (h : tree E) (e : ↥E) :
    ∃ p : X → Prop, p e.val.1 ≠ p e.val.2 ∧
    ∀ f : ↥E, f ≠ e → p f.val.1 = p f.val.2 := by
  have k := h.2 _ (erase_ssubset e.property)
  unfold spans at k
  push Not at k
  obtain ⟨p,hp,x,y,ne⟩ := k
  refine ⟨p,?_,fun f g => hp f.val (mem_erase.mpr ⟨fun t => g (Subtype.ext t), f.property⟩)⟩
  intro a
  apply ne; apply h.1 p
  intro f hf
  by_cases eq : f = e.val
  · rw [eq]; exact a
  · exact hp f (mem_erase.mpr ⟨eq,hf⟩)
omit [Fintype X] in
lemma realize {E : Edges X} (h : tree E) (s : Finset ↥E) :
    ∃ c : X → Prop, ∀ f : ↥E, c f.val.1 ≠ c f.val.2 ↔ f ∈ s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => True,by simp⟩
  | @insert e s he ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨p,diff,rest⟩ := isolate h e
    refine ⟨fun x => (c x ↔ p x),?_⟩
    intro f
    dsimp only
    by_cases eq : f = e
    · subst f
      have same : c e.val.1 = c e.val.2 := Classical.byContradiction (fun g => he ((hc e).mp g))
      simp only [same,mem_insert_self,iff_true]
      simp only [ne_eq,eq_iff_iff] at diff ⊢
      tauto
    · rw [rest f eq,mem_insert,or_iff_right eq,← hc]
      simp only [ne_eq,eq_iff_iff]
      tauto

theorem tree_linear {E : Edges X} (h : tree E) : E.card ≤ Fintype.card X := by
  let cut (c : X → Prop) := univ.filter (fun f : ↥E => c f.val.1 ≠ c f.val.2)
  have onto : Function.Surjective cut := by
    intro s
    obtain ⟨c,hc⟩ := realize h s
    use c; ext f
    simp only [cut,mem_filter,mem_univ,true_and]
    exact hc f
  have k := Fintype.card_le_of_surjective cut onto
  rw [Fintype.card_finset,Fintype.card_fun,Fintype.card_prop,Fintype.card_coe,
    Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at k
  exact k

omit [Fintype X] in
lemma scan_iff (s : X → Site) (c : X → Prop) {E : Edges X} (h : optimal s E)
    (test : ℝ → Prop) (mono : ∀ x y : ℝ, x ≤ y → test y → test x) :
    (∃ f ∈ E, c f.1 ≠ c f.2 ∧ test (D (s f.1) (s f.2))) ↔
      ∃ x y, c x ≠ c y ∧ test (D (s x) (s y)) := by
  constructor
  · rintro ⟨f,_,d,a⟩; exact ⟨_,_,d,a⟩
  · rintro ⟨x,y,d,a⟩
    obtain ⟨f,g,k,u⟩ := any_tree h c x y d
    exact ⟨f,g,k,mono _ _ u a⟩
end EM
