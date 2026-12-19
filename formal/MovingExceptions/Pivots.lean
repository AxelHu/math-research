import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Every subspace of coordinate vectors admits a faithful projection
onto as many coordinates as its dimension. -/
namespace MovingExceptions

open Module Submodule

variable {σ F : Type*} [Field F]

theorem basis_card {E : Type*} [AddCommGroup E] [Module F E] (b : Set E) [Fintype b]
    (hi : LinearIndependent F (fun x : b => (x : E))) :
    Fintype.card b = finrank F (span F b) := by
  have h := linearIndependent_iff_card_eq_finrank_span.mp hi
  have hr : Set.range (fun x : b => (x : E)) = b := by
    ext x
    exact ⟨by rintro ⟨y,rfl⟩; exact y.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  change Fintype.card b = finrank F (span F (Set.range (fun x : b => (x : E)))) at h
  rwa [hr] at h

noncomputable def restrictCoords {ι : Type*} (F : Type*) [Field F] (c : ι → σ) :
    (σ → F) →ₗ[F] (ι → F) :=
  LinearMap.pi fun i => LinearMap.proj (c i)

variable [Fintype σ]

theorem coordinate_pivots (W : Submodule F (σ → F)) :
    ∃ c : Fin (finrank F W) ↪ σ,
      ∀ x ∈ W, (∀ i, x (c i) = 0) → x = 0 := by
  classical
  let e (i : σ) : Dual F W := (LinearMap.proj i).comp W.subtype
  obtain ⟨b,hb,he,hi⟩ := exists_linearIndependent F (Set.range e)
  haveI := hi.finite
  letI := Fintype.ofFinite b
  choose j hj using fun u : b => hb u.property
  have hinj : Function.Injective j := by
    intro u v h
    exact Subtype.ext ((hj u).symm.trans ((congrArg e h).trans (hj v)))
  have hzero : (span F b).dualCoannihilator = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro x hx
    rw [he] at hx
    change x = 0
    apply Subtype.ext
    funext i
    exact (mem_dualCoannihilator x).mp hx (e i) (subset_span (Set.mem_range_self i))
  have hc : Fintype.card b = finrank F W := by
    have hr := Subspace.finrank_add_finrank_dualCoannihilator_eq (span F b)
    rw [hzero,finrank_bot,add_zero] at hr
    exact (basis_card b hi).trans hr
  let g := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨⟨j ∘ g,hinj.comp g.injective⟩,?_⟩
  intro x hx hz
  let y : W := ⟨x,hx⟩
  have hmem : y ∈ (span F b).dualCoannihilator := by
    apply (mem_dualCoannihilator y).mpr
    intro l hl
    induction hl using span_induction with
    | mem l hl =>
      let v : b := ⟨l,hl⟩
      obtain ⟨i,hi⟩ := g.surjective v
      change v.val y = 0
      rw [← hj v,← hi]
      exact hz i
    | zero => rfl
    | add _ _ _ _ h₁ h₂ => simp [h₁,h₂]
    | smul _ _ _ h => simp [h]
  rw [hzero,Submodule.mem_bot] at hmem
  exact congrArg Subtype.val hmem

theorem independent_coordinates {ι : Type*} [Fintype ι] {v : ι → σ → F}
    (h : LinearIndependent F v) :
    ∃ c : ι → σ, LinearIndependent F (fun i j => v i (c j)) := by
  let W := span F (Set.range v)
  have hc : Fintype.card ι = finrank F W := linearIndependent_iff_card_eq_finrank_span.mp h
  let g := Fintype.equivFinOfCardEq hc
  obtain ⟨c,hc⟩ := coordinate_pivots W
  refine ⟨c ∘ g,h.map_injOn (restrictCoords F (c ∘ g)) ?_⟩
  intro x hx y hy hxy
  apply sub_eq_zero.mp
  apply hc _ (W.sub_mem hx hy)
  intro j
  obtain ⟨i,rfl⟩ := g.surjective j
  exact sub_eq_zero.mpr (congrFun hxy i)

end MovingExceptions
