module
public import CommutingLifts.CumulantsObstruction

/-!
# Interpolation across one word without any character calculation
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

variable [IsDomain K] [UniqueFactorizationMonoid K]

/-- Extend an arbitrary lower spline across the current word. -/
theorem fit (hE : Interval E) (hf : A.Lower E w f)
    (s : Finset (V × V)) (hs : ∀ p ∈ s, active E (A.read w) p) :
    ∃ q : MvPolynomial V K, ∀ p ∈ s, α K p ∣ A.residue w f p - q := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|hne
    · exact ⟨0,by simp [he]⟩
    obtain ⟨⟨a,b⟩,h,ho⟩ := last_pair s hne fun p hp => hE.forward (hs p hp).1
    let t := s.erase (a,b)
    have ht : ∀ p ∈ t, active E (A.read w) p :=
      fun p hp => hs p (mem_erase.mp hp).2
    obtain ⟨q,hq⟩ := ih t (erase_ssubset h) ht
    let F := fun v => f v - q
    have hl : A.Lower E w F := by
      intro i j he v hv hv'
      unfold F
      rw [sub_sub_sub_cancel_right]
      exact hf i j he v hv hv'
    let P := ∏ p ∈ t, α K p
    have hd : ρ a b P ∣ ρ a b (A.residue w f (a,b) - q) :=
      A.obstruction hE hl (hs _ h) t ho ht hq
    obtain ⟨y,hy⟩ := hd
    refine ⟨q + P*y,?_⟩
    intro p hp
    rw [← sub_sub]
    by_cases e : p = (a,b)
    · subst p
      apply (collapse (a := a) (b := b)).mpr
      rw [map_sub,sub_eq_zero]
      have hr := congrArg (ρ a b) hy
      rw [idempotent,map_mul,idempotent] at hr
      rwa [map_mul]
    · have hm : p ∈ t := mem_erase.mpr ⟨e,hp⟩
      exact dvd_sub (hq p hm) (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hm) _)

theorem assign [Fintype V] (hE : Interval E) (hf : A.Lower E w f) :
    ∃ q : MvPolynomial V K, ∀ i j, E i j → A.read w j < A.read w i →
      X i - X j ∣ f (A.act w (swap i j)) - q := by
  obtain ⟨q,hq⟩ := A.fit hE hf (Finset.univ.filter (active E (A.read w)))
    (fun _ hp => (mem_filter.mp hp).2)
  exact ⟨q,fun i j he hi => hq (i,j) (mem_filter.mpr ⟨mem_univ _,he,hi⟩)⟩

end Stock

end Cumulants

end
end CommutingLifts
