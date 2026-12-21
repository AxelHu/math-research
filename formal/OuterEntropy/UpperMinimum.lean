import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! A one-sided minimum obtained by countable increasing unions. -/

open Filter Topology
namespace OuterEntropy

variable {α : Type*} [Preorder α]

private lemma descend (F : α → ℝ) (hF : ∀ x, 0 ≤ F x) (x : α) {e : ℝ}
    (he : 0 < e) :
    ∃ y, x ≤ y ∧ F y ≤ F x ∧ ∀ z, x ≤ z → F y ≤ F z + e := by
  let S := F '' Set.Ici x
  have hn : S.Nonempty := ⟨F x, x, le_rfl, rfl⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    exact hF z
  obtain ⟨_, ⟨y, hxy, rfl⟩, h⟩ :=
    exists_lt_of_csInf_lt hn (lt_add_of_pos_right (sInf S) he)
  have key (z) (hz : x ≤ z) : F y ≤ F z + e :=
    h.le.trans (add_le_add_left (csInf_le hb ⟨z, hz, rfl⟩) e)
  by_cases hcost : F y ≤ F x
  · exact ⟨y, hxy, hcost, key⟩
  · exact ⟨x, le_rfl, le_rfl, fun z hz => (le_of_not_ge hcost).trans (key z hz)⟩

/-- Any further increase from the output has nonnegative cost. There is
no assumption of global compactness or of a minimum among all outputs. -/
theorem upper_minimum (b : α) (F : α → ℝ) (hF : ∀ x, 0 ≤ F x)
    (close : ∀ x : ℕ → α, Monotone x →
      ∃ y, (∀ n, x n ≤ y) ∧ Tendsto (fun n => F (x n)) atTop (𝓝 (F y))) :
    ∃ y, F y ≤ F b ∧ ∀ z, y ≤ z → F y ≤ F z := by
  let e (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have he (n : ℕ) : 0 < e n := by unfold e; positivity
  choose step higher lower near using fun n x => descend F hF x (he n)
  let x (n : ℕ) : α := Nat.rec b (fun i a => step i a) n
  have hm : Monotone x := monotone_nat_of_le_succ fun n => higher n (x n)
  obtain ⟨y, hy, ht⟩ := close x hm
  have h0 (n : ℕ) : F (x n) ≤ F b := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (lower n (x n)).trans ih
  refine ⟨y, le_of_tendsto ht (Eventually.of_forall h0), ?_⟩
  intro z hz
  have hu := ht.comp (tendsto_add_atTop_nat 1)
  have hd : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hv : Tendsto (fun n => F z + e n) atTop (𝓝 (F z)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := F z)).add hd
  exact le_of_tendsto_of_tendsto' hu hv fun n => near n (x n) z ((hy n).trans hz)

end OuterEntropy
