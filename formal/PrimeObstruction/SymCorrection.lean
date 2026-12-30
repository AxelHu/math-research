import PrimeObstruction.SymTarget

/-!
# Independent corrections

A correction for p is trivial at every q that does not refine p.
Among maps of the same rank, refinement is equivalence up to
relabelling. The target then transforms under the same relabelling,
so redundant copies of a configuration cause no conflict.
-/

noncomputable section
namespace PrimeObstruction.Symmetric

open Finset
open CayleyGame (derived common common_mem lift_derived)

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {b : X} {r d : ℕ} {w : FreeGroup (X ⊕ Y)}

lemma local_correction (e : X ≃ Y) (hd : 0 < d) (hs : Fintype.card (X ⊕ Y → Y) ≤ 2^d)
    {p : X ⊕ Y → Y} (hp : p ∈ level X Y r)
    (h : Invariant b (derived (lower X Y r) d ⊔ kernel p) w) :
    ∃ v ∈ commutator (FreeGroup (X ⊕ Y)), v ∈ lower X Y r ∧
      FreeGroup.map p (w*v) = FreeGroup.map p (target e b w p) ∧
      ∀ q : X ⊕ Y → Y, ¬ Refines q p → FreeGroup.map q v = 1 := by
  classical
  obtain ⟨hg, hr⟩ := mem_level.mp hp
  let s := univ.filter fun q : X ⊕ Y → Y => ¬ Refines q p
  have ht : s.card ≤ 2^d := (card_le_univ s).trans hs
  have hi := lift_derived kernel (FreeGroup.map p) (lower X Y r) hd ht (by
    intro q hq
    rw [Subgroup.map_le_map_iff, ← hr]
    exact lower_le hg (mem_filter.mp hq).2)
  obtain ⟨g, he⟩ := target_exists e b hg
  have hm : w⁻¹ * act g w ∈ derived (lower X Y r) d ⊔ kernel p :=
    QuotientGroup.eq.mp (h g).symm
  have hj : FreeGroup.map p (w⁻¹ * act g w) ∈
      (derived (lower X Y r) d).map (FreeGroup.map p) := by
    have hk : (kernel p).map (FreeGroup.map p) = ⊥ :=
      (Subgroup.map_eq_bot_iff _).mpr le_rfl
    rw [← sup_bot_eq ((derived (lower X Y r) d).map _), ← hk, ← Subgroup.map_sup]
    exact Subgroup.mem_map_of_mem _ hm
  obtain ⟨v, hv, hv'⟩ := Subgroup.mem_map.mp (hi hj)
  have hout (q : X ⊕ Y → Y) (hq : ¬ Refines q p) : FreeGroup.map q v = 1 :=
    MonoidHom.mem_ker.mp ((common_mem kernel).mp hv.2 q (mem_filter.mpr ⟨mem_univ _, hq⟩))
  refine ⟨v, hv.1, ?_, ?_, hout⟩
  · simp only [lower, Subgroup.mem_iInf]
    exact fun q hq => MonoidHom.mem_ker.mpr
      (hout q (fun he' => (not_le_of_gt (hq.2.trans_eq hr.symm)) he'.compare.1))
  rw [map_mul, hv', map_mul, map_inv, mul_inv_cancel_left, he]

lemma corrections (e : X ≃ Y) (hd : 0 < d) (hs : Fintype.card (X ⊕ Y → Y) ≤ 2^d)
    (h : ∀ p ∈ level X Y r, Invariant b (derived (lower X Y r) d ⊔ kernel p) w)
    (s : Finset (X ⊕ Y → Y)) (hs' : s ⊆ level X Y r) :
    ∃ v ∈ commutator (FreeGroup (X ⊕ Y)), v ∈ lower X Y r ∧
      (∀ p ∈ s, FreeGroup.map p (w*v) = FreeGroup.map p (target e b w p)) ∧
      ∀ q : X ⊕ Y → Y, (∀ p ∈ s, ¬ Refines q p) → FreeGroup.map q v = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Subgroup.one_mem _, Subgroup.one_mem _, by simp, fun _ _ => map_one _⟩
  | @insert p s _ ih =>
    obtain ⟨hp, ht⟩ := insert_subset_iff.mp hs'
    obtain ⟨v, hv, hl, he, hn⟩ := ih ht
    have eqrank (q) (hq : q ∈ s) : rank q = rank p :=
      (mem_level.mp (ht hq)).2.trans (mem_level.mp hp).2.symm
    by_cases hh : ∃ q ∈ s, Refines p q
    · obtain ⟨q, hq, hq'⟩ := hh
      have href := hq'.compare.2 (eqrank q hq).ge
      refine ⟨v, hv, hl, ?_, fun a ha => hn a (fun i hi => ha i (mem_insert_of_mem hi))⟩
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · rw [target_equiv e b w hq' href]
        exact href.project (he q hq)
      exact he i hi
    push Not at hh
    obtain ⟨u, hu, hu', hu'', hz⟩ := local_correction e hd hs hp (h p hp)
    refine ⟨v*u, Subgroup.mul_mem _ hv hu, Subgroup.mul_mem _ hl hu', ?_, ?_⟩
    · intro i hi
      rw [← mul_assoc, map_mul]
      rcases mem_insert.mp hi with rfl | hi
      · rw [map_mul, hn i hh, mul_one, ← map_mul, hu'']
      rw [hz i (fun ht' => hh i hi (ht'.compare.2 (eqrank i hi).le)), mul_one, he i hi]
    intro a ha
    rw [map_mul, hz a (ha p (mem_insert_self _ _)), mul_one]
    exact hn a (fun i hi => ha i (mem_insert_of_mem hi))

end PrimeObstruction.Symmetric
