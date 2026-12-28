import Query
noncomputable section
namespace EM
open Finset
open scoped Classical
variable {α β : Type} (d : Data α β)
inductive Result (C : Block α β) where
 | witness (z : α × β) (hz : z ∈ pairs C) (zero : val d z = 0)
 | bound (L : ℝ) (lo : 0 < L) (hi : L ≤ 1) (safe : ∀ z ∈ pairs C, L ≤ val d z)
def best (C : Block α β) (ne : (pairs C).Nonempty) :=
  Classical.choose (exists_min_image (pairs C) (val d) ne)
lemma best_spec (C : Block α β) (ne : (pairs C).Nonempty) :
    best d C ne ∈ pairs C ∧ ∀ z ∈ pairs C, val d (best d C ne) ≤ val d z :=
  Classical.choose_spec (exists_min_image (pairs C) (val d) ne)
def baseCase (C : Block α β) : Result d C := by
  by_cases ne : (pairs C).Nonempty
  · let z := best d C ne
    have s := best_spec d C ne
    by_cases h : val d z = 0
    · exact .witness z s.1 h
    · have g : 0 < val d z := lt_of_le_of_ne (score_pos _ _) (Ne.symm h)
      exact .bound (min 1 (val d z)) (lt_min one_pos g) (min_le_left ..)
        (fun x hx => (min_le_right ..).trans (s.2 x hx))
  · exact .bound 1 one_pos le_rfl (fun z hz => (ne ⟨z,hz⟩).elim)
def record {n : ℕ} (v : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (j : Fin n) :=
  ∀ i : Fin n, i < j → v (π j) < v (π i)
def minima (C : Block α β) (h : large C) (i : Slot) :=
  val d (best d (child C i) (childNE h i))
def prior (C : Block α β) (π : Order) (j : ℕ) (L : ℝ) :=
  ∀ i : Slot, i.val < j → ∀ z ∈ pairs (child C (π i)), L ≤ val d z
structure Trace (C : Block α β) (h : large C) (π : Order) (j : ℕ) where
  result : Result d C
  calls : List Slot
  tests : Slot → Option {L : ℝ // 0 < L ∧ L ≤ 1}
  nodup : calls.Nodup
  paid : ∀ k ∈ calls, j ≤ k.val ∧ record (minima d C h) π k

variable (C : Block α β) (h : large C) (π : Order)
def walk (o : Oracle) (subcall : ∀ i, Result d (child C i))
    (j : ℕ) (L : ℝ) (lo : 0 < L) (hi : L ≤ 1) (inv : prior d C π j L) :
    Trace d C h π j := by
  by_cases hj : j < 1024
  · let k : Slot := ⟨j,hj⟩
    let log (tail : Slot → Option {z : ℝ // 0 < z ∧ z ≤ 1}) (i : Slot) :=
      if i = k then some (⟨L,lo,hi⟩ : {z : ℝ // 0 < z ∧ z ≤ 1}) else tail i
    let B := child C (π k)
    let ans := query o d B (childNE h (π k)) L lo hi
    have step (z : ℝ) (le : z ≤ L) (safe : ∀ x ∈ pairs B, z ≤ val d x) :
        prior d C π (j+1) z := by
      intro i a x hx
      by_cases e : i.val = j
      · have eq : i = k := Fin.ext e
        subst i; exact safe x hx
      · exact le.trans (inv i (by omega) x hx)
    by_cases hit : ans.val
    · have r : record (minima d C h) π k := by
        intro i a
        obtain ⟨x,hx,lt⟩ := ans.property.1 hit
        exact lt_of_lt_of_le (lt_of_le_of_lt ((best_spec d B (childNE h (π k))).2 x hx) lt)
          (inv i a _ (best_spec d _ (childNE h (π i))).1)
      cases subcall (π k) with
      | witness z hz zero =>
        refine ⟨.witness z (child_sub C _ hz) zero,[k],log (fun _ => none),by simp,?_⟩
        simpa using (show j ≤ k.val ∧ record (minima d C h) π k from ⟨le_rfl,r⟩)
      | bound z l _ safe =>
        let tail := walk o subcall (j+1) (min L z) (lt_min lo l)
          ((min_le_left ..).trans hi) (step _ (min_le_left ..)
            (fun x hx => (min_le_right ..).trans (safe x hx)))
        refine ⟨tail.result,k :: tail.calls,log tail.tests,List.nodup_cons.mpr ⟨?_,tail.nodup⟩,?_⟩
        · intro m
          have f : j+1 ≤ j := (tail.paid k m).1
          omega
        · intro i m
          rcases List.mem_cons.mp m with e|g
          · subst i; exact ⟨le_rfl,r⟩
          · exact ⟨Nat.le_of_succ_le (tail.paid i g).1,(tail.paid i g).2⟩
    · have le : L/4 ≤ L := by linarith
      let tail := walk o subcall (j+1) (L/4) (by positivity) (le.trans hi)
        (step _ le (fun x hx => (ans.property.2 hit x hx).le))
      refine ⟨tail.result,tail.calls,log tail.tests,tail.nodup,fun i m =>
        ⟨Nat.le_of_succ_le (tail.paid i m).1,(tail.paid i m).2⟩⟩
  · refine ⟨.bound L lo hi ?_,[],(fun _ => none),by simp,by simp⟩
    intro z hz
    obtain ⟨i,hh⟩ := all_pairs C π hz
    exact inv i (by omega) z hh
termination_by 1024 - j

def solve (o : Oracle) (shuffle : Block α β → Order) (b : Block α β) : Result d b :=
  if big : large b then
    (walk d b big (shuffle b) o (fun i => solve o shuffle (child b i))
      0 1 one_pos le_rfl (by intro i a; omega)).result
  else baseCase d b
termination_by size b
decreasing_by exact (shrink_size big i).1.trans_lt (shrink_size big i).2
end EM
