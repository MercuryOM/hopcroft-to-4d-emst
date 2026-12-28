import Lift
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
noncomputable section
namespace EM
open Finset
open scoped Classical
variable {X : Type}
abbrev Edges (X : Type) := Finset (X × X)
def spans (E : Edges X) : Prop :=
  ∀ c : X → Prop, (∀ f ∈ E, c f.1 = c f.2) → ∀ x y, c x = c y
def tree (E : Edges X) : Prop := spans E ∧ ∀ F : Edges X, F ⊂ E → ¬spans F
def len (s : X → Site) (f : X × X) := Real.sqrt (D (s f.1) (s f.2))
def optimal (s : X → Site) (E : Edges X) : Prop :=
  tree E ∧ ∀ F : Edges X, tree F → ∑ f ∈ E, len s f ≤ ∑ f ∈ F, len s f
lemma prune {E : Edges X} (h : spans E) :
    ∃ F ⊆ E, tree F := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases k : ∃ F : Edges X, F ⊂ E ∧ spans F
    · obtain ⟨F,hf,g⟩ := k
      obtain ⟨G,gg,t⟩ := ih F hf g
      exact ⟨G,gg.trans hf.1,t⟩
    · exact ⟨E,Subset.rfl,h,fun F a b => k ⟨F,a,b⟩⟩
lemma flip_eq {a b p q : Prop} (h : a ≠ b) (g : p ≠ q) :
    (a ↔ p) = (b ↔ q) := by
  simp only [ne_eq,eq_iff_iff] at *
  tauto
lemma flip_ne {a b p : Prop} (h : a ≠ b) : (a ↔ p) ≠ (b ↔ p) := by
  simp only [ne_eq,eq_iff_iff] at *
  tauto
lemma exchange {E : Edges X} (h : spans E) (x y : X) (c : X → Prop) (diff : c x ≠ c y) :
    ∃ f ∈ E, c f.1 ≠ c f.2 ∧ spans (insert (x,y) (E.erase f)) := by
  by_contra bad
  let cuts (d : X → Prop) := E.filter (fun e => d e.1 ≠ d e.2)
  have mc (d : X → Prop) (e : X × X) : e ∈ cuts d ↔ e ∈ E ∧ d e.1 ≠ d e.2 := mem_filter
  have kill (n : ℕ) (d : X → Prop) (sub : cuts d ⊆ cuts c) (xy : d x ≠ d y)
      (bound : (cuts d).card ≤ n) : False := by
    induction n generalizing d with
    | zero =>
      apply xy; apply h d
      intro f hf
      by_contra a
      have g := card_pos.mpr (show (cuts d).Nonempty from ⟨f,mem_filter.mpr ⟨hf,a⟩⟩)
      omega
    | succ n ih =>
      obtain ⟨f,he,a⟩ : ∃ f ∈ E, d f.1 ≠ d f.2 := by
        by_contra! g; exact xy (h d g x y)
      have hf : f ∈ cuts d := mem_filter.mpr ⟨he,a⟩
      have k : ¬spans (insert (x,y) (E.erase f)) :=
        fun s => bad ⟨f,he,(mem_filter.mp (sub hf)).2,s⟩
      unfold spans at k
      push Not at k
      obtain ⟨p,hp,u,v,hu⟩ := k
      have eq : p x = p y := hp _ (mem_insert_self ..)
      have rest (e) (m : e ∈ E) (ne : e ≠ f) := hp e (mem_insert_of_mem (mem_erase.mpr ⟨ne,m⟩))
      have pf : p f.1 ≠ p f.2 := by
        intro ef
        apply hu; apply h p
        intro e m
        by_cases g : e = f
        · exact g.symm ▸ ef
        · exact rest e m g
      let b (z : X) := (d z ↔ p z)
      have lt : cuts b ⊂ cuts d := by
        constructor
        · intro e m
          obtain ⟨me,de⟩ := (mc b e).mp m
          refine mem_filter.mpr ⟨me,?_⟩
          by_cases g : e = f
          · subst e; exact a
          · intro same; apply de; unfold b; rw [same,rest e me g]
        · intro le
          have neq := ((mc b f).mp (le hf)).2
          exact neq (flip_eq a pf)
      apply ih b (lt.1.trans sub)
      · unfold b; rw [eq]
        exact flip_ne xy
      · have := card_lt_card lt; omega
  exact kill _ c Subset.rfl diff le_rfl

theorem any_tree {s : X → Site} {E : Edges X} (h : optimal s E)
    (c : X → Prop) (x y : X) (diff : c x ≠ c y) :
    ∃ f ∈ E, c f.1 ≠ c f.2 ∧ D (s f.1) (s f.2) ≤ D (s x) (s y) := by
  obtain ⟨f,hf,hc,g⟩ := exchange h.1.1 x y c diff
  obtain ⟨F,sub,t⟩ := prune g
  have le := (h.2 F t).trans (sum_le_sum_of_subset_of_nonneg sub
    (fun i _ _ => show 0 ≤ len s i from Real.sqrt_nonneg _))
  have k : ∑ e ∈ insert (x,y) (E.erase f), len s e ≤ len s (x,y) + ∑ e ∈ E.erase f, len s e := by
    by_cases m : (x,y) ∈ E.erase f
    · rw [insert_eq_of_mem m]; exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
    · rw [sum_insert m]
  have j := le.trans k
  rw [← add_sum_erase E (len s) hf] at j
  refine ⟨f,hf,hc,?_⟩
  exact (Real.sqrt_le_sqrt_iff (show 0 ≤ D (s x) (s y) from add_nonneg (pos _) (pos _))).mp
    (le_of_add_le_add_right j)
end EM
