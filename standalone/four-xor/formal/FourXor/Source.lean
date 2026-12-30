module

public import FourXor.Mixed
public import FourAlgebra.Angle

@[expose] public section

noncomputable section

namespace FourXor

open FourGame FourAnalysis

open FourAlgebra

variable {n k : ℕ} {H : Mat n} {M : FourAlgebra.Operator n}

/-- The endomorphism and the sum with the identity give the two changes
of coordinates. Both are defined on the mixed-order group. -/
def coordinatesOf (h : GoodPair H M k) : Diagonal (FourAlgebra.Space n) where
  M := AddEquiv.ofBijective M h.unit
  U := AddEquiv.ofBijective _ h.sumUnit
  hU _ := rfl

lemma initial_forms (h : GoodPair H M k) :
    Symplectic (angle H) ∧ Symplectic ((angle H).comp M) ∧
      Function.Bijective (angle H + (angle H).comp M : Pairing (FourAlgebra.Space n)) := by
  have h₁ : Symplectic (angle H) := by
    refine ⟨fun x => ?_, h.angle_first⟩
    rw [angle_apply, h.alternating, map_zero]
  have h₂ : Symplectic ((angle H).comp M) := by
    refine ⟨fun x => ?_, h.angle_first.comp h.unit⟩
    change angle H (M x) x = 0
    rw [angle_apply, h.second, map_zero]
  have he : angle H + (angle H).comp M =
      (angle H).comp (AddMonoidHom.id _ + M) := by
    apply AddMonoidHom.ext
    intro x
    change angle H x + angle H (M x) = angle H (x + M x)
    rw [map_add]
  rw [he]
  exact ⟨h₁,h₂,h.angle_first.comp h.sumUnit⟩

lemma cross_gap (h : GoodPair H M k) :
    Gap (coordinatesOf h) (angle H) ((angle H).comp M) k := by
  intro P Q hp hq
  obtain ⟨T,U,hT,hU,hcard⟩ := h.angle_polarizations P Q hp hq
  let K := (angle H).comp M
  let L := (-K).comp (U-T)
  have hk : Function.Injective K := h.angle_first.1.comp h.unit.1
  refine ⟨L,?_,hcard.le.trans ?_⟩
  · intro x y
    change P x (M y) - Q x y = -(angle H (M (U x - T x)) y)
    have hs : angle H (T x) (M y) = angle H (M (T x)) y := by
      rw [angle_apply, angle_apply, h.selfAdjoint]
    rw [hT, hU, hs, map_sub, map_sub, AddMonoidHom.sub_apply, neg_sub]
  · have : Finite (Set.range L) := Set.finite_range L
    let e : Set.range (U - T) → Set.range L := fun z =>
      ⟨-K z.val, by obtain ⟨x,hx⟩ := z.2; exact ⟨x,by rw [← hx]; rfl⟩⟩
    have he : Function.Injective e := by
      intro x y hxy
      exact Subtype.ext (hk (neg_injective (congrArg Subtype.val hxy)))
    exact Nat.card_le_card_of_injective e he

end FourXor
