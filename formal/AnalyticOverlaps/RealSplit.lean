import AnalyticOverlaps.TestUnion

/-! A deterministic separation tree. Maximize the coordinate minus
a small multiple of its rank. This gives a wide gap even with ties. -/

noncomputable section
namespace AnalyticOverlaps.Test
open Finset
variable {X : Type*} [DecidableEq X]

def Shell (v : X → ℝ) (r M : ℝ) (S T : Finset X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, r/M ≤ |v x - v y| ∧ |v x - v y| ≤ r

omit [DecidableEq X] in
lemma Shell.symm {v : X → ℝ} {r M : ℝ} {S T : Finset X}
    (h : Shell v r M S T) : Shell v r M T S := by
  intro y hy x hx
  rw [abs_sub_comm]
  exact h x hx y hy

/-- A nonconstant set of real coordinates of diameter r can be
split so that every crossing pair has distance between r/M and r,
where M bounds the number of labels. -/
lemma shell_exists (v : X → ℝ) (S : Finset X)
    {M : ℝ} (hM : (S.card : ℝ) ≤ M) {a b : X}
    (ha : a ∈ S) (hb : b ∈ S) (hab : v a < v b) :
    ∃ r : ℝ, v b - v a ≤ r ∧ (∃ x ∈ S, ∃ y ∈ S, r = v y - v x) ∧
      ∃ P Q : Finset X, P.Nonempty ∧ Q.Nonempty ∧ P ⊂ S ∧ Q ⊂ S ∧
        Disjoint P Q ∧ P ∪ Q = S ∧ Shell v r M P Q := by
  obtain ⟨l, hl, hmin⟩ := exists_min_image S v ⟨a, ha⟩
  obtain ⟨u, hu, hmax⟩ := exists_max_image S v ⟨a, ha⟩
  let r := v u - v l
  let d := r/M
  have hr : v b - v a ≤ r := sub_le_sub (hmax b hb) (hmin a ha)
  have hr0 := lt_of_lt_of_le (sub_pos.mpr hab) hr
  have hM0 : 0 < M :=
    lt_of_lt_of_le (Nat.cast_pos.mpr (card_pos.mpr ⟨a, ha⟩)) hM
  have hd : 0 < d := div_pos hr0 hM0
  have hdM : d*M = r := div_mul_cancel₀ _ hM0.ne'
  let R := fun x => S.filter (fun y => v y ≤ v x)
  let score := fun x => v x - d*((R x).card : ℝ)
  obtain ⟨z, hz, hopt⟩ := exists_max_image S score ⟨a, ha⟩
  have hlz : v l < v z := by
    have hzpos : 0 < ((R z).card : ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨z, mem_filter.mpr ⟨hz, le_rfl⟩⟩)
    have huM := le_trans (Nat.cast_le.mpr (card_le_card (filter_subset _ S)) :
        ((R u).card : ℝ) ≤ S.card) hM
    have hscore := hopt u hu
    dsimp only [score] at hscore
    unfold r at hdM
    linarith [mul_pos hd hzpos, mul_le_mul_of_nonneg_left huM hd.le]
  let p := fun x => v x < v z
  have hlp : l ∈ S.filter p := mem_filter.mpr ⟨hl, hlz⟩
  have hzq : z ∈ S.filter (fun x => ¬p x) :=
    mem_filter.mpr ⟨hz, lt_irrefl _⟩
  refine ⟨r, hr, ⟨l, hl, u, hu, rfl⟩, _, _, ⟨l, hlp⟩, ⟨z, hzq⟩, ?_, ?_,
    disjoint_filter_filter_not S S p, filter_union_filter_not_eq p S, ?_⟩
  · exact (ssubset_iff_of_subset (filter_subset _ S)).mpr
      ⟨z, hz, fun h => lt_irrefl _ (mem_filter.mp h).2⟩
  · exact (ssubset_iff_of_subset (filter_subset _ S)).mpr
      ⟨l, hl, fun h => (mem_filter.mp h).2 hlz⟩
  · intro x hx y hy
    obtain ⟨hx, hxz⟩ := mem_filter.mp hx
    obtain ⟨hy, hzy⟩ := mem_filter.mp hy
    change v x < v z at hxz
    have hzy' : v z ≤ v y := not_lt.mp hzy
    have hsub : R x ⊂ R z := by
      have hs : R x ⊆ R z := by
        intro i hi
        obtain ⟨hi, hix⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨hi, hix.trans hxz.le⟩
      exact (ssubset_iff_of_subset hs).mpr
        ⟨z, mem_filter.mpr ⟨hz, le_rfl⟩, fun h => hxz.not_ge (mem_filter.mp h).2⟩
    have hc : ((R x).card : ℝ) + 1 ≤ (R z).card := by
      exact_mod_cast Nat.succ_le_of_lt (card_lt_card hsub)
    have hs := hopt x hx
    dsimp only [score] at hs
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hxz.le.trans hzy'))]
    refine ⟨?_, sub_le_sub (hmax y hy) (hmin x hx)⟩
    change d ≤ _
    linarith [mul_le_mul_of_nonneg_left hc hd.le]

end AnalyticOverlaps.Test
