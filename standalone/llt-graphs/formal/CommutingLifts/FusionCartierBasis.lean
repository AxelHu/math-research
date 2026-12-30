module
public import CommutingLifts.FusionCartierPivot

/-!
# A basis adapted to every simultaneous system of support inequalities
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCartier

open Finset
open scoped Classical

variable {K ι κ : Type*} [Field K] [LinearOrder ι]

abbrev Tags (S : Submodule K (ι → K)) :=
  {a : ι // ∃ f ∈ S, Pivot a f}

variable {S : Submodule K (ι → K)} {W : κ → ι → ℤ}

theorem independent_of_pivot (v : Tags S → ι → K)
    (hp : ∀ a, Pivot a.val (v a)) : LinearIndependent K v := by
  rw [linearIndependent_iff']
  intro s g hz j hj
  by_contra gj
  let t := s.filter fun i => g i ≠ 0
  obtain ⟨a, ha, hmax⟩ := t.exists_max_image Subtype.val
    ⟨j, mem_filter.mpr ⟨hj,gj⟩⟩
  obtain ⟨has, ga⟩ := mem_filter.mp ha
  have h := congrArg (LinearMap.proj (R := K) (φ := fun _ : ι => K) a.val) hz
  rw [map_sum, map_zero, sum_eq_single_of_mem a has] at h
  · exact ga (by simpa [(hp a).1] using h)
  · intro i hi hia
    by_cases e : g i = 0
    · simp [e]
    have hlt := lt_of_le_of_ne (hmax i (mem_filter.mpr ⟨hi,e⟩))
      (fun hh => hia (Subtype.ext hh))
    simp [(hp i).2 _ hlt]

/-- Intersect any subfamily of the half-space tests. -/
def cut (S : Submodule K (ι → K)) (W : κ → ι → ℤ) (s : Set κ) (b : κ → ℤ) :
    Submodule K (ι → K) where
  carrier := {f | f ∈ S ∧ ∀ k ∈ s, Below f (W k) (b k)}
  zero_mem' := ⟨S.zero_mem, by simp [Below]⟩
  add_mem' := by
    rintro f g ⟨hf, h⟩ ⟨hg, h'⟩
    refine ⟨S.add_mem hf hg, ?_⟩
    intro k hk i hi
    by_cases e : f i = 0
    · exact h' k hk i (by simpa [e] using hi)
    exact h k hk i e
  smul_mem' := by
    rintro c f ⟨hf, h⟩
    refine ⟨S.smul_mem c hf, ?_⟩
    intro k hk i hi
    exact h k hk i (fun e => hi (by simp [e]))

variable [Fintype ι]

theorem last_nonzero {f : ι → K} (h : f ≠ 0) :
    ∃ a, f a ≠ 0 ∧ ∀ i, a < i → f i = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  let t := univ.filter fun j => f j ≠ 0
  obtain ⟨a, ha, hmax⟩ := t.exists_max_image id
    ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  refine ⟨a, (mem_filter.mp ha).2, ?_⟩
  intro j hj
  by_contra hh
  exact not_le.mpr hj (hmax j (mem_filter.mpr ⟨mem_univ _,hh⟩))

/-- Elimination below a chosen pivot keeps every prescribed bound. -/
theorem span_cut (v : Tags S → ι → K) (hv : ∀ a, Best S W a.val (v a))
    (s : Set κ) (b : κ → ℤ) :
    Submodule.span K (v '' {a | v a ∈ cut S W s b}) = cut S W s b := by
  let U := cut S W s b
  let L := Submodule.span K (v '' {a | v a ∈ U})
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    exact ha
  have step (a : ι) : ∀ f ∈ U, f a ≠ 0 → (∀ j, a < j → f j = 0) → f ∈ L := by
    refine (wellFounded_lt (α := ι)).induction
      (C := fun i => ∀ f ∈ U, f i ≠ 0 → (∀ j, i < j → f j = 0) → f ∈ L) a ?_
    · intro a ih f hf hfa hf'
      have hn : (f a)⁻¹ • f ∈ U := U.smul_mem _ hf
      have hp : Pivot a ((f a)⁻¹ • f) :=
        ⟨by simp [hfa], fun j hj => by simp [hf' j hj]⟩
      let t : Tags S := ⟨a, _, hn.1, hp⟩
      obtain ⟨hm, ht, hbest⟩ := hv t
      have hu : v t ∈ U := ⟨hm, fun k hk => hbest _ hn.1 hp k _ (hn.2 k hk)⟩
      have hl : v t ∈ L := Submodule.subset_span ⟨t, hu, rfl⟩
      let r := f - f a • v t
      have hr : r ∈ U := U.sub_mem hf (U.smul_mem _ hu)
      have hra : r a = 0 := by
        have he : v t a = 1 := ht.1
        simp [r, he]
      have hrL : r ∈ L := by
        by_cases hz : r = 0
        · rw [hz]
          exact L.zero_mem
        obtain ⟨j, hj, hj'⟩ := last_nonzero hz
        refine ih j ?_ r hr hj hj'
        rcases lt_trichotomy j a with lt | eq | gt
        · exact lt
        · exact (hj (eq.symm ▸ hra)).elim
        · exact (hj (by simp [r, hf' j gt, ht.2 j gt])).elim
      simpa [r] using L.add_mem hrL (L.smul_mem (f a) hl)
  intro f hf
  by_cases hz : f = 0
  · rw [hz]
    exact L.zero_mem
  obtain ⟨a, ha, ha'⟩ := last_nonzero hz
  exact step a f hf ha ha'

theorem simultaneous_basis_of_best (v : Tags S → ι → K)
    (hv : ∀ a, Best S W a.val (v a)) :
    LinearIndependent K v ∧ Submodule.span K (Set.range v) = S ∧
    ∀ s b, Submodule.span K (v '' {a | v a ∈ cut S W s b}) = cut S W s b := by
  refine ⟨independent_of_pivot v (fun a => (hv a).2.1), ?_, span_cut v hv⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (hv i).1
  have hc : cut S W ∅ 0 = S := by
    ext f
    change (f ∈ S ∧ ∀ k ∈ (∅ : Set κ), Below f (W k) 0) ↔ _
    simp
  calc
    S = Submodule.span K (v '' {a | v a ∈ cut S W ∅ 0}) :=
      hc.symm.trans (span_cut v hv ∅ 0).symm
    _ ≤ Submodule.span K (Set.range v) :=
      Submodule.span_mono (Set.image_subset_range _ _)

theorem simultaneous_basis (hc : Contracts S W) :
    ∃ v : Tags S → ι → K, LinearIndependent K v ∧ Submodule.span K (Set.range v) = S ∧
      (∀ a, Best S W a.val (v a)) ∧
      ∀ s b, Submodule.span K (v '' {a | v a ∈ cut S W s b}) = cut S W s b := by
  choose v hv using fun a : Tags S => exists_best hc a.property
  obtain ⟨hi,hs,hd⟩ := simultaneous_basis_of_best v hv
  exact ⟨v,hi,hs,hv,hd⟩

end FusionCartier

end
end CommutingLifts
