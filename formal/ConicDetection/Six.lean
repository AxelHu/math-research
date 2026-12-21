import ConicDetection.ThreeRows
import ConicDetection.Reduction
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum

/-!
# The exact number of effective six-site wirings

At six sites the diagram uses all of S₃ once. The two labelled parties
at a site are accounted for separately all the way to the counting theorem.
-/

namespace ConicDetection.Three

open PhaseDetection.Refinement

theorem wiring_bijective : Function.Bijective wiring := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · have key : ∀ i j : Index, wiring i 0 = wiring j 0 → wiring i 1 = wiring j 1 → i = j := by
      decide
    exact fun i j h => key i j (DFunLike.congr_fun h _) (DFunLike.congr_fun h _)
  · rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_sum]
    decide

variable {F J : Type*} [Field F] [Fintype F] {ψ : AddChar F ℂ}

/-- Five sites are two internally distinct triples with one shared point. -/
theorem five_sites (hF : ringChar F ≠ 2) (hψ : ψ.IsPrimitive)
    {p : Fin 5 → Option F} (hp : Function.Injective p) :
    ∃ π : Fin 5 → Equiv.Perm (Fin 3), Effective p π π ψ := by
  let j : Fin 3 → Fin 5 := ![0,1,2]
  let k : Fin 3 → Fin 5 := ![3,4,0]
  let f : Fin 5 → Index := ![.inl 0,.inl 1,.inl 2,.inr 0,.inr 1]
  have hj : Function.Injective j := by unfold Function.Injective; decide
  have hk : Function.Injective k := by unfold Function.Injective; decide
  obtain ⟨X,Y,hm,hd⟩ := (effective_iff hF hψ).mp
    (detects hF hψ (hp.comp hj) (hp.comp hk))
  refine ⟨wiring ∘ f, (effective_iff hF hψ).mpr ⟨X,Y,?_,hd⟩⟩
  intro t
  have ht := hm (f t)
  fin_cases t <;> exact ht

variable [Fintype J] {p : J → Option F} {π τ : J → Equiv.Perm (Fin 3)}

theorem six_sites_iff (hF : ringChar F ≠ 2) (hψ : ψ.IsPrimitive)
    (hn : Fintype.card J = 6) (hp : Function.Injective p) :
    Effective p π τ ψ ↔ τ = π ∧ Function.Bijective π := by
  classical
  constructor
  · intro hd
    obtain ⟨he, hi, _⟩ := conic_layout hp (Ring.two_ne_zero hF) (by decide)
      (by rw [hn]; decide) hd
    refine ⟨he, (Fintype.bijective_iff_injective_and_card π).mpr ⟨hi, ?_⟩⟩
    rw [hn, Fintype.card_perm, Fintype.card_fin]
    decide
  · rintro ⟨rfl,hπ⟩
    let σ := (Equiv.ofBijective wiring wiring_bijective).trans (Equiv.ofBijective τ hπ).symm
    have hw : τ ∘ σ = wiring := by
      funext t
      exact (Equiv.ofBijective τ hπ).apply_symm_apply (wiring t)
    apply (effective_reindex hF hψ σ).mp
    rw [hw]
    let g := p ∘ σ
    have hi := hp.comp σ.injective
    have he : p ∘ σ = Sum.elim (g ∘ Sum.inl) (g ∘ Sum.inr) := by
      funext t
      cases t <;> rfl
    rw [he]
    exact detects hF hψ (hi.comp Sum.inl_injective) (hi.comp Sum.inr_injective)

/-- There are precisely six factorial labelled pairs of permutation families. -/
theorem six_sites_count (hF : ringChar F ≠ 2) (hψ : ψ.IsPrimitive)
    (hn : Fintype.card J = 6) (hp : Function.Injective p) :
    Nat.card {z : (J → Equiv.Perm (Fin 3)) × (J → Equiv.Perm (Fin 3)) //
      Effective p z.1 z.2 ψ} = 720 := by
  classical
  let T := {z : (J → Equiv.Perm (Fin 3)) × (J → Equiv.Perm (Fin 3)) //
    Effective p z.1 z.2 ψ}
  let f : (J ≃ Equiv.Perm (Fin 3)) → T := fun e =>
    ⟨(e,e), (six_sites_iff hF hψ hn hp).mpr ⟨rfl,e.bijective⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro e e' he
      exact Equiv.ext (congrFun (congrArg (fun z : T => z.val.1) he))
    · rintro ⟨⟨u,v⟩,hu⟩
      obtain ⟨hv,hb⟩ := (six_sites_iff hF hψ hn hp).mp hu
      change v = u at hv
      subst v
      exact ⟨Equiv.ofBijective u hb,rfl⟩
  obtain ⟨e⟩ : Nonempty (J ≃ Equiv.Perm (Fin 3)) := Fintype.card_eq.mp (by
    rw [hn, Fintype.card_perm, Fintype.card_fin]
    decide)
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card,
    Fintype.card_equiv e, hn]
  decide

end ConicDetection.Three
