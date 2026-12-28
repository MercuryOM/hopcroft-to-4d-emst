import Meter
import Top
noncomputable section
namespace EM
open Finset
open scoped Classical
def budget (R : ℝ) (T : ℕ → ℝ) (n : ℕ) : ℝ :=
  if h : 64 ≤ n then
    R*(n+1) + 1024*peak T (n/16) + 8*budget R T (n/16)
  else R*(n+1)
termination_by n
decreasing_by omega
lemma budget_base {R : ℝ} {T : ℕ → ℝ} (hr : 0 ≤ R) (ht : ∀ i, 0 ≤ T i) (n : ℕ) :
    R*(n+1) ≤ budget R T n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [budget]
    split
    · have g := ih (n/16) (by omega)
      have p : 0 ≤ peak T (n/16) := (ht 0).trans (le_peak (by omega))
      linarith [show 0 ≤ R*((n/16:ℕ)+1:ℝ) by positivity]
    · exact le_rfl
lemma budget_recur {R : ℝ} (hr : 0 ≤ R) (T : ℕ → ℝ) :
    Recurrence (budget R T) T (2*R) := by
  intro n hn
  rw [budget,dite_eq_left hn]
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  linarith [mul_le_mul_of_nonneg_left h hr]
variable {α β : Type} (d : Data α β)
structure Trial (C : Block α β) (cap : ℝ) where
  Ω : Type
  fin : Fintype Ω
  ne : Nonempty Ω
  result : Ω → Result d C
  charge : Ω → ℝ
  positive : ∀ w, 0 ≤ charge w
  expected : @mean Ω fin charge ≤ cap
attribute [instance] Trial.fin Trial.ne

variable {R : ℝ} {T : ℕ → ℝ}
    {n : ℕ} (C : Block α β)
def leaf (hr : 0 ≤ R) (ht : ∀ i, 0 ≤ T i) (_sz : size C ≤ n) :
    Trial d C (budget R T n) where
  Ω := Unit
  fin := inferInstance
  ne := inferInstance
  result _ := baseCase d C
  charge _ := R*(n+1)
  positive _ := by positivity
  expected := by rw [mean_const]; exact budget_base hr ht n
def assemble {k : ℕ} (v : Fin k → ℝ) (h8 : H k < 8)
    (W : Fin k → Type) [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)]
    (cost : ∀ i, W i → ℝ) (nonneg : ∀ i w, 0 ≤ cost i w)
    (calls : PermN k → (∀ i, W i) → Finset (Fin k))
    (paid : ∀ π ω j, j ∈ calls π ω → record v π j)
    (result : PermN k → (∀ i, W i) → Result d C)
    (A S : ℝ) (fees : PermN k → (∀ i, W i) → ℝ)
    (posA : ∀ π ω, 0 ≤ fees π ω ∧ fees π ω ≤ A) (posS : 0 ≤ S) (hs : ∀ i, mean (cost i) ≤ S) :
    Trial d C (A + 8*S) where
  Ω := PermN k × (∀ i, W i)
  fin := inferInstance
  ne := inferInstance
  result x := result x.1 x.2
  charge x := fees x.1 x.2 + ∑ j ∈ calls x.1 x.2, cost (x.1 j) (x.2 (x.1 j))
  positive _ := add_nonneg (posA _ _).1 (sum_nonneg (fun _ _ => nonneg _ _))
  expected := le_trans (mean_mono (fun x => add_le_add (posA x.1 x.2).2 le_rfl))
    (joint_cost v h8 W cost nonneg calls paid A S posS hs)
set_option maxRecDepth 32768 in
def branch (o : Oracle) (tm : Meter T) (hr : 0 ≤ R) (ht : ∀ i, 0 ≤ T i) (big : large C) (sz : size C ≤ n) (hn : 64 ≤ n)
    (kid : ∀ i, Trial d (child C i) (budget R T (n/16))) :
    Trial d C (budget R T n) := by
  let W := fun i => (kid i).Ω
  let rest := (i : Slot) → W i
  let tr (π : Order) (ω : rest) : Trace d C big π 0 :=
    walk d C big π o (fun i => (kid i).result (ω i))
      0 1 one_pos le_rfl (by intro i a; omega)
  let A := R*(n+1) + 1024*peak T (n/16)
  have b : 0 ≤ budget R T (n/16) := le_trans (by positivity) (budget_base hr ht _)
  rw [budget,dite_eq_left hn]
  exact assemble d C (k := 1024) (minima d C big) harmonic_lt W
    (fun i => (kid i).charge) (fun i => (kid i).positive)
    (fun π ω => (tr π ω).calls.toFinset)
    (fun π ω j hj => ((tr π ω).paid j (List.mem_toFinset.mp hj)).2)
    (fun π ω => (tr π ω).result) A (budget R T (n/16))
    (fun π ω => R*(n+1) + ∑ i, invoice tm (tr π ω) i)
    (fun π ω => ⟨add_nonneg (by positivity) (invoice_total tm ht sz (tr π ω)).1,
      add_le_add le_rfl (invoice_total tm ht sz (tr π ω)).2⟩) b (fun i => (kid i).expected)

def simulate (o : Oracle) (tm : Meter T) (hr : 0 ≤ R) (ht : ∀ i, 0 ≤ T i) (k : ℕ) (b : Block α β)
    (sz : size b ≤ k) : Trial d b (budget R T k) := by
  by_cases big : large b
  · have hk : 64 ≤ k := by unfold size at sz; unfold large at big; omega
    exact branch d b o tm hr ht big sz hk (fun i =>
      simulate o tm hr ht (k/16) (child b i)
        ((shrink_size big i).1.trans (Nat.div_le_div_right sz)))
  · exact leaf d b hr ht sz
termination_by k
decreasing_by omega

theorem randomized_reduction {a c : ℝ} (ha : 1 ≤ a) (hc : 0 ≤ c)
    (o : Oracle) (tm : Meter T) (hr : 0 ≤ R) (ht : ∀ i, 0 ≤ T i) :
    (∀ {u v : ℕ} (P : Fin u → V) (A : Fin v → Line),
      let run := simulate (prepare P A) o tm hr ht (u+v) (rootBlock P A) (root_size P A)
      (∀ w, Correct P A (decode P A (run.result w))) ∧
      mean run.charge ≤ budget R T (u+v)) ∧
    (Big T (rate a c) → Big (budget R T) (rate a c)) ∧
    (Little T (fun n : ℕ => (n:ℝ)^(4/3:ℝ)) →
      Little (budget R T) (fun n : ℕ => (n:ℝ)^(4/3:ℝ))) := by
  refine ⟨?_,transfer_big (budget_recur hr T) ha hc,transfer_little (budget_recur hr T)
    (by norm_num : (1:ℝ) < 4/3)⟩
  intro u v P A run
  exact ⟨fun w => decode_ok P A _,run.expected⟩
end EM


