import CayleyGame.Kernels

/-!
# Lifting derived series through a quotient

A derived subgroup at depth d has enough entries to assign a
different one to each of at most 2^d prescribed normal subgroups.
The proof splits the index set in half and uses functoriality of
subgroup commutators. No normal-form theorem for words is required.
-/

namespace CayleyGame

open scoped commutatorElement
open Subgroup

variable {I G H : Type*} [Group G] [Group H]

private lemma halves (T : Finset I) (k : ℕ) (h : T.card ≤ 2 * k) :
    ∃ L R : Finset I, L ⊆ T ∧ R ⊆ T ∧ L.card ≤ k ∧ R.card ≤ k ∧
      ∀ i ∈ T, i ∈ L ∨ i ∈ R := by
  classical
  obtain ⟨L, hL, hc⟩ := Finset.exists_subset_card_eq (min_le_left T.card k)
  refine ⟨L, T \ L, hL, Finset.sdiff_subset, hc.le.trans (min_le_right _ _), ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset hL, hc]
    omega
  · intro i hi
    exact or_iff_not_imp_left.mpr fun hn => Finset.mem_sdiff.mpr ⟨hi, hn⟩

variable (K : I → Subgroup G) [∀ i, (K i).Normal]

private lemma common_comm {T L R : Finset I} (h : ∀ i ∈ T, i ∈ L ∨ i ∈ R) :
    ⁅common K L, common K R⁆ ≤ _root_.commutator G ⊓ common K T := by
  refine le_inf (commutator_mono le_top le_top) ?_
  intro x hx
  apply (common_mem K).mpr
  intro i hi
  have hp := commutator_le_inf (common K L) (common K R) hx
  rcases h i hi with hl | hr
  · exact (common_mem K).mp hp.1 i hl
  · exact (common_mem K).mp hp.2 i hr

variable (q : G →* H) (B : Subgroup G)

private lemma tree_step {d : ℕ} {T : Finset I} (h : T.card ≤ 2 ^ (d + 1))
    (ih : ∀ L ⊆ T, L.card ≤ 2 ^ d → (derived B d).map q ≤ (common K L).map q) :
    (derived B (d + 1)).map q ≤ (_root_.commutator G ⊓ common K T).map q := by
  rw [pow_succ, mul_comm] at h
  obtain ⟨L, R, hL, hR, hl, hr, hc⟩ := halves T _ h
  rw [derived, map_commutator]
  refine (commutator_mono (ih L hL hl) (ih R hR hr)).trans ?_
  rw [← map_commutator]
  exact map_mono (common_comm K hc)

private lemma tree {d : ℕ} {T : Finset I} (h : T.card ≤ 2 ^ d)
    (hb : ∀ i ∈ T, B.map q ≤ (K i).map q) :
    (derived B d).map q ≤ (common K T).map q := by
  induction d generalizing T with
  | zero =>
    rw [pow_zero] at h
    rcases T.eq_empty_or_nonempty with he | ⟨i, hi⟩
    · refine map_mono (fun x hx => (common_mem K).mpr ?_)
      simp [he]
    refine (hb i hi).trans (map_mono ?_)
    exact fun x hx => (common_mem K).mpr fun j hj => (Finset.card_le_one.mp h i hi j hj) ▸ hx
  | succ d ih =>
    refine (tree_step K q B h ?_).trans (map_mono inf_le_right)
    exact fun L hL hl => ih hl (fun i hi => hb i (hL hi))

theorem lift_derived {d : ℕ} {T : Finset I} (hd : 0 < d) (h : T.card ≤ 2 ^ d)
    (hb : ∀ i ∈ T, B.map q ≤ (K i).map q) :
    (derived B d).map q ≤ (_root_.commutator G ⊓ common K T).map q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact tree_step K q B h (fun L hL hl => tree K q B hl (fun i hi => hb i (hL hi)))

variable [Fintype I] [DecidableEq I]

theorem lift_stage (S : Finset I) {d : ℕ} (hd : 0 < d)
    (h : Fintype.card I - S.card ≤ 2 ^ d) :
    (derived (stage K S.card) d).map (QuotientGroup.mk' (joint K S)) ≤
      (_root_.commutator G ⊓ common K Sᶜ).map (QuotientGroup.mk' (joint K S)) := by
  apply lift_derived K _ _ hd (by rwa [Finset.card_compl])
  intro i hi
  rw [Subgroup.map_le_map_iff, QuotientGroup.ker_mk', ← joint_insert]
  exact stage_le K (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi)]; omega)

end CayleyGame
