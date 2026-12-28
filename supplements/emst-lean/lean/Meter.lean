import ProductMean
noncomputable section
namespace EM
open Finset
structure Meter (T : ℕ → ℝ) where
  cost : ∀ {X : Type} [Fintype X], (X → Site) → ℝ
  valid : ∀ {X : Type} [Fintype X] (s : X → Site), Function.Injective s → Nonempty X →
    0 ≤ cost s ∧ cost s ≤ T (Fintype.card X)

variable {α β : Type} {T : ℕ → ℝ} {d : Data α β} {C : Block α β} {h : large C} {π : Order}
def invoice (tm : Meter T) (t : Trace d C h π 0) (i : Slot) :=
  match t.tests i with
  | none => (0:ℝ)
  | some z => tm.cost (site d (child C (π i)) z.val)
lemma invoice_bound (tm : Meter T) (ht : ∀ i, 0 ≤ T i) {n : ℕ} (sz : size C ≤ n)
    (t : Trace d C h π 0) (i : Slot) :
    0 ≤ invoice tm t i ∧ invoice tm t i ≤ peak T (n/16) := by
  unfold invoice
  cases t.tests i with
  | none => exact ⟨le_rfl,(ht 0).trans (le_peak (by omega))⟩
  | some z =>
    have ne : Nonempty (Vert (child C (π i))) := by
      obtain ⟨x,hx⟩ := childNE h (π i)
      exact ⟨.inl ⟨x.1,(mem_product.mp hx).1⟩⟩
    have g := tm.valid _ (distinct d _ z.property.1 z.property.2) ne
    rw [query_size] at g
    exact ⟨g.1,g.2.trans (le_peak ((shrink_size h _).1.trans (Nat.div_le_div_right sz)))⟩
lemma invoice_total (tm : Meter T) (ht : ∀ i, 0 ≤ T i) {n : ℕ} (sz : size C ≤ n)
    (t : Trace d C h π 0) :
    0 ≤ ∑ i, invoice tm t i ∧ ∑ i, invoice tm t i ≤ 1024*peak T (n/16) := by
  constructor
  · exact sum_nonneg (fun i _ => (invoice_bound tm ht sz t i).1)
  · have e := sum_le_sum (s := univ) (fun i _ => (invoice_bound tm ht sz t i).2)
    simpa [Slot] using e
end EM
