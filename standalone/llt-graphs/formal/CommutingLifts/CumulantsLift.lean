module
public import CommutingLifts.CumulantsFit
public import CommutingLifts.CumulantsPrefix

/-!
# Existence and necessity of every leading product on arbitrary interval graphs
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Stock
open Equiv Finset MvPolynomial Differences
open scoped Classical

variable {V L K : Type*} [LinearOrder V] [LinearOrder L] [CommRing K]
    (A : Stock V L) {E : V → V → Prop} {w : A.Word}
    {f : A.Word → MvPolynomial V K} {i j k : V}

variable [IsDomain K] [UniqueFactorizationMonoid K] [Fintype V]

/-- The necessary divisibility uses only the order and the congruences. -/
theorem lead (hE : Interval E) (hf : A.Spl E f) (w : A.Word)
    (he : ∀ u, u < w → f u = 0) (r : V × V → MvPolynomial V K)
    (hr : ∀ p, r p ∣ α K p) : pivot r E (A.read w) ∣ f w := by
  rw [pivot,← Finset.prod_filter]
  refine (Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => hr p)).trans ?_
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hn
    have hp' := hE.forward (mem_filter.mp hp).2.1
    have hq' := hE.forward (mem_filter.mp hq).2.1
    apply separate _ _ _ _ hp'.ne hq'.ne hn
    intro h
    have h₁ : p.1 = q.2 := congrArg Prod.fst h
    have h₂ : p.2 = q.1 := congrArg Prod.snd h
    exact lt_asymm hq' (h₁ ▸ h₂ ▸ hp')
  intro p hp
  obtain ⟨h,hi⟩ := (mem_filter.mp hp).2
  have hc := hf _ _ h w
  rw [he _ (A.swap_lt (hE.forward h) hi),sub_zero] at hc
  exact hc

variable [Fintype L]

theorem extend (hE : Interval E) (hf : A.Through E w f) :
    ∃ k, A.Spl E k ∧ ∀ u, u ≤ w → k u = f u := by
  induction w using (wellFounded_gt (α := A.Word)).induction generalizing f with
  | h w ih =>
    let s := Finset.univ.filter (w < ·)
    by_cases hs : s.Nonempty
    · let v := s.min' hs
      have hv : w < v := (Finset.mem_filter.mp (s.min'_mem hs)).2
      have previous (u : A.Word) (h : u < v) : u ≤ w :=
        le_of_not_gt (fun h' => h.not_ge (s.min'_le _ (mem_filter.mpr ⟨mem_univ _,h'⟩)))
      have hl : A.Lower E v f :=
        fun i j h u hu hu' => hf i j h u (previous _ hu) (previous _ hu')
      obtain ⟨q,hq⟩ := A.assign hE hl
      obtain ⟨k,hk,he⟩ := ih v hv (A.patch hE hl hq)
      exact ⟨k,hk,fun u hu => (he u (hu.trans hv.le)).trans
        (Function.update_of_ne (hu.trans_lt hv).ne _ _)⟩
    · have hall (u : A.Word) : u ≤ w :=
        le_of_not_gt fun h => hs ⟨u,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      exact ⟨f,fun i j h u => hf i j h u (hall _) (hall _),fun _ _ => rfl⟩

/-- A direct triangular lift for any interval graph and any stock,
valid over a UFD. This does not use a modular-law hypothesis. -/
theorem lift (hE : Interval E) (w : A.Word) (r : V × V → MvPolynomial V K)
    (hr : ∀ p, α K p ∣ r p) :
    ∃ f : A.Word → MvPolynomial V K, A.Spl E f ∧
      (∀ u, u < w → f u = 0) ∧ f w = pivot r E (A.read w) := by
  have hf : A.Lower E w (fun _ => (0 : MvPolynomial V K)) := by
    intro _ _ _ _ _ _
    simp
  have hq : A.Fits E w (fun _ => 0) (pivot r E (A.read w)) := by
    intro i j he hi
    rw [zero_sub,dvd_neg,pivot,← Finset.prod_filter]
    exact (hr (i,j)).trans
      (Finset.dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_univ _,he,hi⟩))
  obtain ⟨f,h,he⟩ := A.extend hE (A.patch hE hf hq)
  exact ⟨f,h,fun u hu => (he _ hu.le).trans (Function.update_of_ne hu.ne _ _),
    (he _ le_rfl).trans (Function.update_self _ _ _)⟩

end Stock

end Cumulants

end
end CommutingLifts
