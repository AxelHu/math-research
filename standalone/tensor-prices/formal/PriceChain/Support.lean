module
public import PriceChain.Phase

@[expose] public section

/-!
# Recovering the common affine map from readout permutations

The coordinate permutations and the sum permutation have a common
additive part. The last readout forces it to commute with the field
generator. No preservation of scalar multiplication is assumed.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y]

abbrev Site := Fin 4 ⊕ Bool

def centered (π : X ≃ Y) : X ≃ Y := π.trans (Equiv.subRight (π 0))

lemma centered_zero (π : X ≃ Y) : centered π 0 = 0 := sub_self _

def rearrange (π : Site → X ≃ Y) (w : Quadruple X) : Quadruple Y :=
  fun i => π (.inl i) (w i)

def Compatible (ξ : K) (π : Site → X ≃ Y) : Prop :=
  ∀ w i, six ξ i (rearrange π w) = π i (six ξ i w)

variable {ξ : K} {π : Site → X ≃ Y}

lemma Compatible.center (h : Compatible ξ π) :
    Compatible ξ (fun i => centered (π i)) := by
  intro w i
  have he : rearrange (fun i => centered (π i)) w =
      rearrange π w - rearrange π 0 := rfl
  rw [he,map_sub,h,h,map_zero]
  rfl

lemma Compatible.axis (h : Compatible ξ π) (i : Fin 4) (x : X) :
    centered (π (.inl i)) x = centered (π (.inr false)) x := by
  have he := h.center (Pi.single i x) (.inr false)
  change ∑ j, centered (π (.inl j)) ((Pi.single i x : Quadruple X) j) =
    centered (π (.inr false)) (∑ j, (Pi.single i x : Quadruple X) j) at he
  rw [sum_eq_single_of_mem i (mem_univ _),Pi.single_eq_same,
    sum_eq_single_of_mem i (mem_univ _),Pi.single_eq_same] at he
  · exact he
  · intro j _ hj; rw [Pi.single_eq_of_ne hj]
  intro j _ hj
  rw [Pi.single_eq_of_ne hj,centered_zero]

lemma Compatible.add (h : Compatible ξ π) (x y : X) :
    centered (π (.inr false)) (x+y) =
      centered (π (.inr false)) x + centered (π (.inr false)) y := by
  have he := h.center ![x,y,0,0] (.inr false)
  simpa [six,rearrange,Fin.sum_univ_four,h.axis,centered_zero] using he.symm

lemma Compatible.smul (h : Compatible ξ π) (x : X) :
    centered (π (.inr false)) (ξ • x) = ξ • centered (π (.inr false)) x := by
  have he := h.center ![0,ξ • x,0,0] (.inr true)
  have hf := h.center ![0,0,x,0] (.inr true)
  simp [six,rearrange,h.axis,centered_zero] at he hf
  exact he.trans hf.symm

lemma generator_linear {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    (hξ : Algebra.adjoin (ZMod p) ({ξ} : Set K) = ⊤)
    (f : X ≃ Y) (ha : ∀ x y, f (x+y) = f x + f y)
    (hs : ∀ x, f (ξ • x) = ξ • f x) : IsLinearMap K f := by
  refine ⟨ha,fun a => ?_⟩
  have h : a ∈ Algebra.adjoin (ZMod p) ({ξ} : Set K) := by rw [hξ]; trivial
  refine Algebra.adjoin_induction (p := fun b _ => ∀ x, f (b • x) = b • f x)
    ?_ ?_ ?_ ?_ h
  · rintro b (rfl : b = ξ); exact hs
  · intro c x
    rw [← ZMod.natCast_zmod_val c,map_natCast,Nat.cast_smul_eq_nsmul,
      Nat.cast_smul_eq_nsmul]
    exact map_nsmul (AddMonoidHom.mk' f ha) c.val x
  · intro b c _ _ hb hc x
    rw [add_smul,add_smul,ha,hb,hc]
  intro b c _ _ hb hc x
  rw [mul_smul,mul_smul,hb,hc]

theorem Compatible.affine {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    (h : Compatible ξ π) (hξ : Algebra.adjoin (ZMod p) ({ξ} : Set K) = ⊤) :
    ∃ e : X ≃ₗ[K] Y, ∀ w, rearrange π w = simultaneous e w + rearrange π 0 := by
  let e := (centered (π (.inr false))).toLinearEquiv (generator_linear hξ _ h.add h.smul)
  refine ⟨e,fun w => ?_⟩
  funext i
  change π (.inl i) (w i) = centered (π (.inr false)) (w i) + π (.inl i) 0
  rw [← h.axis i]
  exact (sub_add_cancel _ _).symm

def Relabel (ξ : K) (f : Quadruple X → UnitAddCircle)
    (g : Quadruple Y → UnitAddCircle) : Prop :=
  ∃ (π : Site → X ≃ Y) (a : Site → X → UnitAddCircle),
    ∀ w, ∃ v, (∀ i, six ξ i v = π i (six ξ i w)) ∧
      g v - f w = ∑ i, a i (six ξ i w)

variable {f : Quadruple X → UnitAddCircle} {g : Quadruple Y → UnitAddCircle}

lemma PhaseMatch.relabel (h : PhaseMatch ξ f g) : Relabel ξ f g := by
  obtain ⟨e,t,a,ha⟩ := h
  refine ⟨fun i => e.toEquiv.trans (Equiv.addRight (six ξ i t)),
    a,fun w => ⟨simultaneous e w + t,fun i => ?_,ha w⟩⟩
  rw [map_add]
  change six ξ i (simultaneous e w) + six ξ i t = e (six ξ i w) + six ξ i t
  congr 1
  rcases i with i|(_|_)
  · rfl
  · change ∑ j, e (w j) = e (∑ j, w j)
    rw [map_sum]
  change e (w 1) + ξ • e (w 2) = e (w 1 + ξ • w 2)
  rw [map_add,map_smul]

theorem relabel_iff {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    (hξ : Algebra.adjoin (ZMod p) ({ξ} : Set K) = ⊤) :
    Relabel ξ f g ↔ PhaseMatch ξ f g := by
  refine ⟨?_,PhaseMatch.relabel⟩
  rintro ⟨π,a,ha⟩
  have he (w : Quadruple X) :
      (∀ i, six ξ i (rearrange π w) = π i (six ξ i w)) ∧
      g (rearrange π w) - f w = ∑ i, a i (six ξ i w) := by
    obtain ⟨v,hv,hg⟩ := ha w
    have hv' : v = rearrange π w := funext fun i => hv (.inl i)
    subst v
    exact ⟨hv,hg⟩
  obtain ⟨e,hu⟩ := Compatible.affine (π := π) (fun w => (he w).1) hξ
  exact ⟨e,rearrange π 0,a,fun w => by simpa only [hu w] using (he w).2⟩

end
end PhasePrices.Chain
