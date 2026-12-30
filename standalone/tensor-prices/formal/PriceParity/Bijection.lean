module
public import PriceParity.Edge

@[expose] public section

/-!
# A genuine bijection of slots

Two nonzero paired blocks cannot share an output. The complementary
projection in the inverse comparison is central, and the other
inclusion factors through that complement. Applying existence in
both directions gives a bijection of all nonlinear slots.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

variable {A B : Type} {a b c z v : Code K I} {f : A → Code K I} {g : B → Code K I}

lemma small_bijective {f : Phase I Y} {T : X →ₗ[K] Y}
    (hs : Small L f T) (hb : Function.Bijective T) : Quadratic L f := by
  constructor
  intro W _ _ x
  let e := LinearEquiv.ofBijective T hb
  have hx : post T (post e.symm.toLinearMap x) = x :=
    Subtype.ext (funext fun w => funext fun i => e.apply_symm_apply _)
  rw [post_one,← hx]
  exact hs.act _

variable {e : z.space ≃ₗ[K] v.space} {t : I → v.space}
    (he : cls L z.phase = cls L (affine v.phase e.toLinearMap t))

include he in
theorem Slot.exclusive (s : Slot a z) (r : Slot b v) (u : Slot c z)
    (h : s.Edge r e) (hk : u.Edge r e) (hd : s.out.comp u.ins = 0) :
    Quadratic L c.phase := by
  have hs := (blocks_small _ (inverse_comparison _ (s.compare r e he)) h.1.2).1
  let P := (LinearMap.fst K _ _).comp (s.e.symm.toLinearMap.comp u.ins)
  have hu : mainBlock (u.change r e) = (backBlock (s.change r e).symm).comp P := by
    apply LinearMap.ext
    intro x
    change r.out (e (u.ins x)) = r.out (e (s.e (P x,0)))
    have hh : s.e.symm (u.ins x) = (P x,0) := Prod.ext rfl (LinearMap.congr_fun hd x)
    rw [← hh,s.e.apply_symm_apply]
  have hr := hs.comp P
  rw [← hu] at hr
  have h₀ := (blocks_main _ (u.compare r e he)).small_other (hr.shift _)
  exact small_bijective h₀ hk.2

include he in
lemma Frame.inject (p : Frame L z f) (q : Frame L v g)
    (hf : ∀ i, Nonlinear L (f i)) (hg : ∀ i, Strong L (g i)) :
    ∃ σ : A → B, Function.Injective σ ∧ ∀ i, (p.atSlot i).Edge (q.atSlot (σ i)) e := by
  choose σ h using fun i => (p.atSlot i).cross he q (hf i) hg
  refine ⟨σ,?_,h⟩
  intro i j hij
  by_contra hn
  have ht := h i
  rw [hij] at ht
  exact (hf j).2 ((p.atSlot i).exclusive he _ _ ht (h j) (p.disj i j hn))

include he in
theorem Frame.bijection [Fintype A] [Fintype B] (p : Frame L z f) (q : Frame L v g)
    (hf : ∀ i, Nonlinear L (f i)) (hg : ∀ i, Nonlinear L (g i))
    (hp : ∀ i, Strong L (f i)) (hq : ∀ i, Strong L (g i)) :
    ∃ σ : A ≃ B, ∀ i, MatchAt (code L z) (f i) (g (σ i)) := by
  obtain ⟨σ,hs,ht⟩ := p.inject he q hf hq
  obtain ⟨τ,hu,_⟩ := q.inject (inverse_comparison _ he) p hg hp
  have hc := le_antisymm (Fintype.card_le_of_injective σ hs) (Fintype.card_le_of_injective τ hu)
  have hb := (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hs,hc⟩
  exact ⟨Equiv.ofBijective σ hb,fun i => (p.atSlot i).matching he _ (ht i)⟩


end
end PhasePrices.Parity
