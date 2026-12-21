import CayleyGame.Profile

/-! # One pass through the orbits advances the derived series -/

noncomputable section

namespace CayleyGame

open scoped commutatorElement

variable (D : Type*) [Group D] [Fintype D] {I X Q G : Type*} [Group G] [MulAction D X]

theorem advance {B : Subgroup G} [B.Normal] {φ : X → G} {v : X}
    (h : Stable D B φ v) {x : X} (hx : x ∈ MulAction.orbit D v) :
    Stable D ⁅B,B⁆ (smooth D φ v) x := by
  have hs (u : D) : φ (u • v) * (φ v)⁻¹ ∈ B := by
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply,
        map_mul, map_inv, h, mul_inv_cancel]
  let f : D → B := fun u => ⟨_, hs u⟩
  let W := fun a => (Finset.univ.toList.map (fun u : D => f (u*a))).prod
  have hW (a : D) : B.subtype (W a) = smooth D φ v (a • v) := by
    unfold W smooth
    rw [map_list_prod, List.map_map]
    simp only [Function.comp_def, f, mul_smul]
    rfl
  have he (a : D) : Abelianization.of (W a) = ∏ u : D, Abelianization.of (f u) := by
    unfold W
    rw [map_list_prod, List.map_map, Finset.prod_map_toList]
    exact Fintype.prod_equiv (Equiv.mulRight a) _ _ (fun _ => rfl)
  obtain ⟨a, rfl⟩ := hx
  intro u
  rw [← mul_smul]
  apply QuotientGroup.eq.mpr
  rw [← Subgroup.map_subtype_commutator]
  refine Subgroup.mem_map.mpr ⟨(W (u*a))⁻¹ * W a, ?_, by rw [map_mul, map_inv, hW, hW]⟩
  rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, he, he, inv_mul_cancel]

variable {L : I → X → Q} {K : I → Subgroup G} [∀ i, (K i).Normal]

private theorem pass_list (B : Subgroup G) [B.Normal] (hL : Symmetries D L)
    {g φ : X → G} {j : ℕ} (hp : Profile D g j φ) (hc : Compatible L K φ)
    (h : ∀ x, Stable D B φ x) (vs : List X) :
    ∃ ψ : X → G, Profile D g (j + vs.length) ψ ∧ Compatible L K ψ ∧
      (∀ x, Stable D B ψ x) ∧
      ∀ v ∈ vs, ∀ x ∈ MulAction.orbit D v, Stable D ⁅B,B⁆ ψ x := by
  induction vs with
  | nil => exact ⟨φ, hp, hc, h, by simp⟩
  | cons v vs ih =>
    obtain ⟨ψ, hp', hc', hs, ht⟩ := ih
    refine ⟨smooth D ψ v, by rw [List.length_cons, ← Nat.add_assoc]; exact profile_smooth D hp' v,
      compatible_smooth D hL hc' v, fun x => stable_smooth D (hs x) v, ?_⟩
    intro y hy x hx
    rcases List.mem_cons.mp hy with rfl | hy
    · exact advance D (hs y) hx
    · exact stable_smooth D (ht y hy x hx) v

/-- The number of distinct row orbits, including those with stabilizers. -/
def orbitCount (X : Type*) [MulAction D X] : ℕ := Nat.card (MulAction.orbitRel.Quotient D X)

variable [Finite X]

theorem sweep (B : Subgroup G) [B.Normal] (hL : Symmetries D L)
    {g φ : X → G} {j : ℕ} (hp : Profile D g j φ) (hc : Compatible L K φ)
    (h : ∀ x, Stable D B φ x) :
    ∃ ψ : X → G, Profile D g (j + orbitCount D X) ψ ∧ Compatible L K ψ ∧
      ∀ x, Stable D ⁅B,B⁆ ψ x := by
  let O := MulAction.orbitRel.Quotient D X
  letI : Fintype O := Fintype.ofFinite _
  let vs : List X := (Finset.univ : Finset O).toList.map Quotient.out
  have hl : vs.length = orbitCount D X := by
    simp [vs, orbitCount, Nat.card_eq_fintype_card, O]
  obtain ⟨ψ, hp', hc', _, ht⟩ := pass_list D B hL hp hc h vs
  refine ⟨ψ, hl ▸ hp', hc', fun x => ?_⟩
  let q := Quotient.mk (MulAction.orbitRel D X) x
  apply ht q.out (List.mem_map.mpr ⟨q, by simp, rfl⟩)
  exact MulAction.orbitRel_apply.mp (Quotient.exact q.out_eq.symm)

theorem repeat_sweep (B : Subgroup G) [B.Normal] (hL : Symmetries D L)
    {g φ : X → G} {j : ℕ} (hp : Profile D g j φ) (hc : Compatible L K φ)
    (h : ∀ x, Stable D B φ x) (d : ℕ) :
    ∃ ψ : X → G, Profile D g (j + orbitCount D X * d) ψ ∧ Compatible L K ψ ∧
      ∀ x, Stable D (derived B d) ψ x := by
  induction d with
  | zero => exact ⟨φ, by simpa using hp, hc, h⟩
  | succ d ih =>
    obtain ⟨ψ, hp', hc', hs⟩ := ih
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact sweep D (derived B d) hL hp' hc' hs

end CayleyGame
