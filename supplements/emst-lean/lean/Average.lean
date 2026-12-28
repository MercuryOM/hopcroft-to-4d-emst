import Records
noncomputable section
namespace EM
set_option maxRecDepth 32768
open Finset
open scoped Classical
variable {n : ℕ}
def wins (v : Fin n → ℝ) (π : PermN n) : ℝ :=
  ∑ j : Fin n, if record v π j then (1:ℝ) else 0
def avg (f : PermN n → ℝ) := (∑ π, f π) / (Fintype.card (PermN n) : ℝ)
theorem average_wins (v : Fin n → ℝ) : avg (wins v) ≤ H n := by
  have key := sum_le_sum (s := univ) (fun j _ => record_bound v j)
  rw [sum_comm,← mul_sum] at key
  have eq := Fin.sum_univ_eq_sum_range (fun j => 1/((j:ℝ)+1)) n
  rw [eq] at key
  unfold avg wins
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact key
variable {α β : Type} {d : Data α β} {C : Block α β} {h : large C}
theorem calls_bound {π : Order} {j : ℕ} (t : Trace d C h π j) :
    (t.calls.length : ℝ) ≤ wins (minima d C h) π := by
  let s := t.calls.toFinset
  have e : s.card = t.calls.length := List.toFinset_card_of_nodup t.nodup
  rw [← e]
  calc
    _ = ∑ _i ∈ s, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ s, (if record (minima d C h) π i then (1:ℝ) else 0) := by
      apply sum_le_sum; intro i hi
      rw [ite_eq_left (t.paid i (List.mem_toFinset.mp hi)).2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; split <;> norm_num)
lemma avg_lt (v : Fin n → ℝ) (f : PermN n → ℝ) (le : ∀ π, f π ≤ wins v π)
    (h8 : H n < 8) : avg f < 8 :=
  lt_of_le_of_lt (le_trans (div_le_div_of_nonneg_right (sum_le_sum
    (s := univ) (fun π _ => le π)) (by positivity)) (average_wins v)) h8
lemma expected_charge {v : Slot → ℝ} (f : Order → ℝ) {A B : ℝ}
    (hb : 0 ≤ B) (le : ∀ π, f π ≤ A + wins v π * B) :
    avg f ≤ A + 8*B := by
  have h := sum_le_sum (s := univ) (fun π _ => le π)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul] at h
  have r := mul_le_mul_of_nonneg_right ((average_wins v).trans harmonic_lt.le) hb
  have p : 0 < (Fintype.card Order : ℝ) := by positivity
  calc
    avg f ≤ _ := div_le_div_of_nonneg_right h p.le
    _ = A + avg (wins v) * B := by unfold avg; field_simp
    _ ≤ _ := add_le_add le_rfl r

theorem recurrence_step (t : ∀ π, Trace d C h π 0)
    (q sub : Order → Slot → ℝ) {A T S : ℝ}
    (hs : 0 ≤ S) (ht : ∀ π j, q π j ≤ T)
    (hc : ∀ π j, j ∈ (t π).calls → sub π j ≤ S) :
    avg (fun π => A + (∑ j, q π j) + ∑ j ∈ (t π).calls.toFinset, sub π j)
    ≤ A + 1024*T + 8*S := by
  apply expected_charge (v := minima d C h) _ hs
  intro π
  apply add_le_add
  · apply add_le_add le_rfl
    have a := sum_le_sum (s := univ) (fun j _ => ht π j)
    simpa [Slot] using a
  · have a := sum_le_sum (s := (t π).calls.toFinset)
      (fun j hj => hc π j (List.mem_toFinset.mp hj))
    rw [sum_const,nsmul_eq_mul,List.toFinset_card_of_nodup (t π).nodup] at a
    exact a.trans (mul_le_mul_of_nonneg_right (calls_bound _) hs)
end EM

