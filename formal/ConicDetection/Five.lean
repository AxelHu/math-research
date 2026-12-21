import ConicDetection.FivePattern

/-!
# Exact detection criterion for five conic sites and three rows

Any permutation compatible with a witness at one site is excluded at
every other site. Conversely the missing permutation can be adjoined
at a site of the other sign to complete the two triples.
-/

namespace ConicDetection.Three

open Equiv.Perm PhaseDetection.Refinement

variable {F J : Type*} [Field F] [Fintype F] {ψ : AddChar F ℂ}
    {p : J → Option F} {π τ : J → S3}

namespace Five

/-- Complete each label by assigning the extra permutation to t. -/
def site (e : Labeling J) (t : J) (σ : S3) : J := (e.symm σ).getD t

theorem site_inj (e : Labeling J) (t : J) (ht : sign (firstPerm e t) ≠ sign (e none))
    {a b : S3} (hs : sign a = sign b) (he : site e t a = site e t b) : a = b := by
  obtain ⟨_|i,rfl⟩ := e.surjective a <;> obtain ⟨_|j,rfl⟩ := e.surjective b <;>
    simp [site] at he
  · rfl
  · subst j
    exact (ht hs.symm).elim
  · subst i
    exact (ht hs).elim
  · rw [he]

theorem effective_pair (hF : ringChar F ≠ 2) (hψ : ψ.IsPrimitive)
    (hp : Function.Injective p) (e : Labeling J) (q : Option (Fin 3)) :
    Effective p (firstPerm e) (secondPerm e q) ψ := by
  obtain ⟨t,ht,hq⟩ := shared_site e q
  let u (a : Index) := p (site e t (wiring a))
  have hl : Function.Injective (u ∘ Sum.inl) := by
    intro i j h
    exact Sum.inl.inj (wiring_bijective.1 (site_inj e t (a := wiring (.inl i))
      (b := wiring (.inl j)) ht (by simp) (hp h)))
  have hr : Function.Injective (u ∘ Sum.inr) := by
    intro i j h
    exact Sum.inr.inj (wiring_bijective.1 (site_inj e t (a := wiring (.inr i))
      (b := wiring (.inr j)) ht (by simp) (hp h)))
  have hu : Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) = u := by
    funext a
    cases a <;> rfl
  have he := detects hF hψ hl hr
  rw [hu] at he
  obtain ⟨X,Y,hm,hd⟩ := (effective_iff hF hψ).mp he
  refine (effective_iff hF hψ).mpr ⟨X,Y,?_,hd⟩
  have lookup (σ : S3) (i : Fin 3) :
      read p (site e t σ) (Y i) = read p (site e t σ) (X (σ i)) := by
    obtain ⟨a,rfl⟩ := wiring_bijective.2 σ
    exact (hm a i).1
  intro j i
  have hj : read p j (Y i) = read p j (X (firstPerm e j i)) := by
    simpa [site, firstPerm] using lookup (firstPerm e j) i
  refine ⟨hj,?_⟩
  rcases hq j with h | ⟨rfl,h⟩
  · rw [h]
    exact hj
  · rw [h]
    simpa [site] using lookup (e none) i

variable [Fintype J]

theorem pattern_of_effective (hF : ringChar F ≠ 2) (hψ : ψ.IsPrimitive)
    (hn : Fintype.card J = 5) (hp : Function.Injective p) (h : Effective p π τ ψ) :
    FivePattern π τ := by
  classical
  obtain ⟨X,Y,hm,hd⟩ := (effective_iff hF hψ).mp h
  have hall (ρ : J → S3) (hr : ∀ j i, read p j (Y i) = read p j (X (ρ j i))) :
      Function.Injective ρ := by
    have hρ : Match (read p) ρ ρ X Y := fun j i => ⟨hr j i, hr j i⟩
    exact distinct_permutations (conic_agreement hp) (by omega) (Ring.two_ne_zero hF) hρ hd
  have hπ := hall π (fun j i => (hm j i).1)
  have hτ := hall τ (fun j i => (hm j i).2)
  have hnew (t : J) (σ : S3) (hσ : ∀ i, read p t (Y i) = read p t (X (σ i)))
      (j : J) (hj : j ≠ t) : π j ≠ σ := by
    let ρ := fun s => if s = t then σ else π s
    have hi : Function.Injective ρ := by
      apply hall
      intro s i
      by_cases hs : s = t
      · subst s
        simpa [ρ] using hσ i
      · simpa [ρ,hs] using (hm s i).1
    simpa [ρ,hj] using hi.ne hj
  have missing (t : J) (ht : τ t ≠ π t) (j : J) : π j ≠ τ t := by
    by_cases hj : j = t
    · subst j
      exact ht.symm
    · exact hnew t (τ t) (fun i => (hm t i).2) j hj
  refine ⟨hπ, or_iff_not_imp_left.mpr ?_⟩
  intro hne
  obtain ⟨t,ht⟩ := Function.ne_iff.mp hne
  refine ⟨t,missing t ht,?_,?_⟩
  · intro hs
    have hconst := constant_of_same_sign (f := fun k => read p t (X k)) ht.symm hs
      (fun i => (hm t i).1.symm.trans (hm t i).2)
    haveI : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨j,hj⟩ := exists_ne t
    exact hnew t (π j) (fun i => (hm t i).1.trans (hconst _ _)) j hj rfl
  · intro j hj
    by_contra hdiff
    obtain ⟨e,he⟩ := exists_labeling hn hπ
    have hu (s : J) (hs : τ s ≠ π s) : e none = τ s := by
      apply firstPerm_missing e
      rw [he]
      exact missing s hs
    exact hj (hτ ((hu j hdiff).symm.trans (hu t ht)))

end Five

/-- The complete five-site criterion for the two labelled parties. -/
theorem five_sites_iff [Fintype J] (hF : ringChar F ≠ 2) (hψ : ψ.IsPrimitive)
    (hn : Fintype.card J = 5) (hp : Function.Injective p) :
    Effective p π τ ψ ↔ FivePattern π τ := by
  refine ⟨Five.pattern_of_effective hF hψ hn hp, fun h => ?_⟩
  obtain ⟨e,q,rfl,rfl⟩ := Five.of_pattern hn h
  exact Five.effective_pair hF hψ hp e q

end ConicDetection.Three
