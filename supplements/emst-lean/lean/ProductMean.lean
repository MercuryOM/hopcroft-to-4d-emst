import Average
import Rates
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
noncomputable section
namespace EM
open Finset
open scoped Classical
variable {X Y : Type} [Fintype X] [Fintype Y]
def mean (f : X → ℝ) := (∑ x, f x) / (Fintype.card X : ℝ)
lemma mean_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (by positivity)
lemma mean_const [Nonempty X] (a : ℝ) : mean (fun _ : X => a) = a := by
  have p : 0 < (Fintype.card X : ℝ) := by positivity
  unfold mean; rw [sum_const,nsmul_eq_mul,card_univ]; field_simp
lemma mean_add (f g : X → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  unfold mean; rw [sum_add_distrib,add_div]
lemma mean_sum {I : Type} (s : Finset I) (f : I → X → ℝ) :
    mean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, mean (f i) := by
  unfold mean; rw [sum_comm,div_eq_mul_inv,sum_mul]; simp only [div_eq_mul_inv]
lemma mean_prod (f : X × Y → ℝ) :
    mean f = mean (fun x => mean (fun y => f (x,y))) := by
  unfold mean
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  simp only [div_eq_mul_inv,← sum_mul,mul_inv]
  ring
lemma marginal {I : Type} [Fintype I] [DecidableEq I] (W : I → Type)
    [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] (i : I) (f : W i → ℝ) :
    mean (fun ω : ∀ k, W k => f (ω i)) = mean f := by
  let e := Equiv.piSplitAt i W
  let g : W i × (∀ j : {j // j ≠ i}, W j.val) → ℝ := fun p => f p.1
  have h : mean (fun ω : ∀ k, W k => f (ω i)) = mean g := by
    unfold mean
    rw [Fintype.card_congr e,← e.sum_comp g]; rfl
  rw [h,mean_prod]; simp only [g,mean_const]

lemma record_cost {n : ℕ} {v : Fin n → ℝ} (π : PermN n)
    (W : Fin n → Type) [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)]
    (cost : ∀ i, W i → ℝ) (nonneg : ∀ i w, 0 ≤ cost i w)
    (calls : (∀ k, W k) → Finset (Fin n))
    (paid : ∀ ω j, j ∈ calls ω → record v π j)
    {S : ℝ} (hs : ∀ i, mean (cost i) ≤ S) :
    mean (fun ω => ∑ j ∈ calls ω, cost (π j) (ω (π j))) ≤ wins v π * S := by
  let s := univ.filter (record v π)
  have h : ∀ ω, calls ω ⊆ s := fun ω j hj => mem_filter.mpr ⟨mem_univ _,paid ω j hj⟩
  have e : wins v π = (s.card : ℝ) := by
    rw [wins,← sum_filter]; simp [s]
  rw [e]
  calc
    _ ≤ mean (fun ω : ∀ k, W k => ∑ j ∈ s, cost (π j) (ω (π j))) :=
      mean_mono (fun ω => sum_le_sum_of_subset_of_nonneg (h ω) (fun j _ _ => nonneg _ _))
    _ = ∑ j ∈ s, mean (cost (π j)) := by
      rw [mean_sum s (fun j (ω : ∀ k, W k) => cost (π j) (ω (π j)))]
      exact sum_congr rfl (fun j _ => marginal W (π j) (cost (π j)))
    _ ≤ ∑ _j ∈ s, S := sum_le_sum (fun j _ => hs _)
    _ = _ := by rw [sum_const,nsmul_eq_mul]
theorem joint_cost {n : ℕ} (v : Fin n → ℝ) (h8 : H n < 8)
    (W : Fin n → Type) [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)]
    (cost : ∀ i, W i → ℝ) (nonneg : ∀ i w, 0 ≤ cost i w)
    (calls : PermN n → (∀ k, W k) → Finset (Fin n))
    (paid : ∀ π ω j, j ∈ calls π ω → record v π j)
    (A S : ℝ) (posS : 0 ≤ S) (hs : ∀ i, mean (cost i) ≤ S) :
    mean (fun x : PermN n × (∀ k, W k) =>
      A + ∑ j ∈ calls x.1 x.2, cost (x.1 j) (x.2 (x.1 j))) ≤ A + 8*S := by
  rw [mean_prod]
  calc
    _ ≤ mean (fun π => A + wins v π * S) := by
      apply mean_mono; intro π
      rw [mean_add,mean_const]
      exact add_le_add le_rfl (record_cost π W cost nonneg (calls π) (paid π) hs)
    _ = A + avg (wins v)*S := by
      rw [mean_add,mean_const]; unfold mean avg; rw [← sum_mul]; ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right
      ((average_wins v).trans h8.le) posS)
end EM
