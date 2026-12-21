import CayleyGame.Profile
import CayleyGame.Tree

/-!
# Correcting one player set without changing the others

Choose the target from the set of projected values on a row orbit.
This depends only on that set. Two rows identified by any player
in S therefore receive exactly the same correction. The construction
works in an arbitrary group with prescribed normal subgroups.
-/

noncomputable section

namespace CayleyGame

variable {I X Q G H : Type*} [Group G] (D : Type*) [Group D] [MulAction D X]

private def pick (s : Set H) (h : s.Nonempty) : H := h.choose

private def target (f : X → H) (x : X) : H :=
  pick _ (Set.range_nonempty (fun u : D => f (u • x)))

private lemma target_eq {f : X → H} {x y : X}
    (h : Set.range (fun u : D => f (u • x)) = Set.range (fun u : D => f (u • y))) :
    target D f x = target D f y := by
  unfold target
  congr 1

private lemma target_mem (f : X → H) (x : X) : ∃ u : D, f (u • x) = target D f x :=
  (Set.range_nonempty (fun u : D => f (u • x))).choose_spec

private lemma target_smul (f : X → H) (x : X) (v : D) :
    target D f (v • x) = target D f x := by
  apply target_eq
  ext t
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u*v, by simp only [mul_smul]⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u*v⁻¹, by simp only [← mul_smul, inv_mul_cancel_right]⟩

variable [Group H]

private lemma rep (q : G →* H) (C : Subgroup G) :
    ∃ lift : H → G, ∀ t ∈ C.map q, lift t ∈ C ∧ q (lift t) = t := by
  classical
  have h (t : H) : ∃ g : G, t ∈ C.map q → g ∈ C ∧ q g = t := by
    by_cases ht : t ∈ C.map q
    · obtain ⟨g, hg⟩ := Subgroup.mem_map.mp ht
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => (ht h).elim⟩
  choose lift hlift using h
  exact ⟨lift, hlift⟩

variable [Fintype I] [DecidableEq I] [Fintype D]
variable {L : I → X → Q} {K : I → Subgroup G} [∀ i, (K i).Normal]

/-- Orbit differences admit lifts in the allowed correction subgroup. -/
def Ready (K : I → Subgroup G) [∀ i, (K i).Normal] (S : Finset I) (φ : X → G) : Prop :=
  ∀ (x : X) (u : D),
    (QuotientGroup.mk' (joint K S) (φ x))⁻¹ * QuotientGroup.mk' (joint K S) (φ (u • x)) ∈
      (commutator G ⊓ common K Sᶜ).map (QuotientGroup.mk' (joint K S))

omit [Fintype D] in
lemma ready_of_stable {φ : X → G} (S : Finset I) (d : ℕ) (hd : 0 < d)
    (hsize : Fintype.card I - S.card ≤ 2 ^ d)
    (hs : ∀ x, Stable D (derived (stage K S.card) d) φ x) : Ready D K S φ := by
  intro x u
  apply lift_stage K S hd hsize
  exact Subgroup.mem_map.mpr ⟨(φ x)⁻¹ * φ (u • x), QuotientGroup.eq.mp (hs x u).symm,
    by rw [map_mul, map_inv]⟩

theorem correct (hL : Symmetries D L) {g φ : X → G} {j : ℕ}
    (hp : Profile D g j φ) (hc : Compatible L K φ)
    (S : Finset I) (hs : Ready D K S φ) :
    ∃ ψ : X → G, Profile D g j ψ ∧ Compatible L K ψ ∧
      (∀ x, Stable D (joint K S) ψ x) ∧
      ∀ T : Finset I, ¬ T ⊆ S → ∀ x,
        QuotientGroup.mk' (joint K T) (ψ x) = QuotientGroup.mk' (joint K T) (φ x) := by
  let q := QuotientGroup.mk' (joint K S)
  let C := commutator G ⊓ common K Sᶜ
  obtain ⟨lift, hl⟩ := rep q C
  let f := fun x => q (φ x)
  let Δ := fun x => (f x)⁻¹ * target D f x
  have hm (x : X) : Δ x ∈ C.map q := by
    obtain ⟨u, hu⟩ := target_mem D f x
    unfold Δ
    rw [← hu]
    exact hs x u
  let c := fun x => lift (Δ x)
  let ψ := fun x => φ x * c x
  have hcorr (x : X) : c x ∈ C := (hl _ (hm x)).1
  have outside (x : X) (i : I) (hi : i ∉ S) : c x ∈ K i :=
    (common_mem K).mp (hcorr x).2 i (Finset.mem_compl.mpr hi)
  have hh (x : X) : q (ψ x) = target D f x := by
    unfold ψ c
    rw [map_mul, (hl _ (hm x)).2]
    unfold Δ f
    rw [mul_inv_cancel_left]
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hp
    refine ⟨a, fun x => ?_⟩
    have hz : Abelianization.of (c x) = 1 := by
      rw [← MonoidHom.mem_ker, Abelianization.ker_of]
      exact (hcorr x).1
    unfold ψ
    rw [map_mul, hz, mul_one, ha]
  · intro i x y hxy
    unfold ψ
    rw [map_mul, map_mul, hc i x y hxy]
    by_cases hi : i ∈ S
    · have he (x y : X) (h : L i x = L i y) : f x = f y :=
        quotient_mono (ker_le K hi) (hc i x y h)
      have ht : target D f x = target D f y := by
        apply target_eq
        exact congrArg Set.range (funext fun u => he _ _ (hL u i x y hxy))
      unfold c Δ
      rw [ht, he x y hxy]
    · have hz (z : X) : QuotientGroup.mk' (K i) (c z) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (outside z i hi)
      rw [hz, hz]
  · intro x u
    exact (hh _).trans ((target_smul D f x u).trans (hh x).symm)
  · intro T hT x
    obtain ⟨i, hi, hsi⟩ := Finset.not_subset.mp hT
    have hz : QuotientGroup.mk' (joint K T) (c x) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (ker_le K hi (outside x i hsi))
    unfold ψ
    rw [map_mul, hz, mul_one]

end CayleyGame
