module

public import FourAlgebra.Angle
public import FourGame.Weyl

@[expose] public section

/-!
# The reverse direction of the minimum formula

The pairing on the commutator image is perfect, even when the original
residual is degenerate. Polarize there, then use the negative transpose
to put the square-root-size label in the first argument. This module
uses the finite hyperbolic splitting proved in FourGame.Weyl.
-/

noncomputable section

namespace FourAlgebra

open FourGame

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- Factor an alternating residual through its image. -/
theorem image_pairing (J : Pairing G) (hj : Symplectic J) (E : G →+ G)
    (ha : ∀ x, J (E x) x = 0) :
    ∃ A : Pairing E.range, Symplectic A ∧
      ∀ x y, A (E.rangeRestrict x) (E.rangeRestrict y) = J (E x) y := by
  choose lift h using (fun z : E.range => (show ∃ x, E x = z.val from z.property))
  have hsk (x y : G) : J (E x) y = -J (E y) x := by
    have he := ha (x+y)
    rw [map_add E, map_add J, AddMonoidHom.add_apply, map_add, map_add, ha, ha,
      zero_add, add_zero] at he
    exact eq_neg_of_add_eq_zero_left he
  have he (z : E.range) (y : G) : J z.val (lift (E.rangeRestrict y)) = J z.val y := by
    rw [← h z, hsk, h (E.rangeRestrict y)]
    exact (hsk (lift z) y).symm
  let A : Pairing E.range := AddMonoidHom.mk'
    (fun z : E.range => AddMonoidHom.mk' (fun w : E.range => J z.val (lift w))
      (by
        intro u v
        change J z.val (lift (u+v)) = J z.val (lift u) + J z.val (lift v)
        rw [← h z, hsk, h, AddSubgroup.coe_add, map_add J, AddMonoidHom.add_apply,
          neg_add, ← h u, ← h v, ← hsk (lift z), ← hsk (lift z)]))
    (by
      intro x y
      apply AddMonoidHom.ext
      intro z
      exact DFunLike.congr_fun (map_add J x.val y.val) (lift z))
  refine ⟨A, ⟨?_,dual_bijective A ?_⟩,fun x y => he (E.rangeRestrict x) y⟩
  · intro x
    change J x.val (lift x) = 0
    rw [← h x, ha]
  · intro x y hxy
    apply Subtype.ext
    apply hj.perfect.1
    apply AddMonoidHom.ext
    intro z
    rw [← he x z, ← he y z]
    exact DFunLike.congr_fun hxy (E.rangeRestrict z)

theorem small_difference (J K : Pairing G) (hj : Symplectic J) (hk : Symplectic K)
    (E : G →+ G) (ha : ∀ x, J (E x) x = 0) :
    ∃ D : G →+ G, (∀ x y, K (D x) y + K x (D y) = J (E x) y) ∧
      Nat.card (Set.range D) ^ 2 ≤ Nat.card (Set.range E) := by
  obtain ⟨A,hs,he⟩ := image_pairing J hj E ha
  obtain ⟨B,hb,⟨w⟩⟩ := hs.polarize
  let R : Pairing G := -(pull B.flip E.rangeRestrict)
  let e := AddEquiv.ofBijective K hk.perfect
  let D := e.symm.toAddMonoidHom.comp R
  have hd (x y : G) : K (D x) y = -B (E.rangeRestrict y) (E.rangeRestrict x) :=
    DFunLike.congr_fun (e.apply_symm_apply (R x)) y
  refine ⟨D, fun x y => ?_, ?_⟩
  · rw [hk.skew x (D y), hd, hd, neg_neg, add_comm, ← sub_eq_add_neg,
      ← alt, hb, he]
  · choose p hp using (fun z : Set.range D => z.property)
    let label (z : Set.range D) := w.label (E.rangeRestrict (p z))
    have hi : Function.Injective label := by
      intro z z' h
      apply Subtype.ext
      rw [← hp z, ← hp z']
      apply hk.perfect.1
      apply AddMonoidHom.ext
      intro y
      rw [hd, hd, ← w.evaluate, ← w.evaluate]
      exact congrArg (fun t => -w.phase (E.rangeRestrict y) t) h
    have hc := Nat.card_le_card_of_injective label hi
    rw [WeylBasis, Nat.card_fin] at hc
    exact (Nat.pow_le_pow_left hc 2).trans_eq hs.square

/-- For every fixed T the lower bound for the image of U−T is attained. -/
theorem exact_minimum (J : Pairing G) (hj : Symplectic J) (T M : G →+ G)
    (hk : Symplectic (J.comp M))
    (ht : ∀ x y, J (T x) y + J x (T y) = J x y) :
    ∃ U : G →+ G, (∀ x y, J (M (U x)) y + J (M x) (U y) = J (M x) y) ∧
      Nat.card (Set.range (U-T)) ^ 2 = Nat.card (Set.range (T.comp M - M.comp T)) := by
  let K := J.comp M
  let E := T.comp M - M.comp T
  have he (x y : G) : J (E x) y = K x y - K (T x) y - K x (T y) := by
    change J (T (M x) - M (T x)) y =
      J (M x) y - J (M (T x)) y - J (M x) (T y)
    rw [map_sub J, AddMonoidHom.sub_apply, eq_sub_iff_add_eq.mpr (ht (M x) y)]
    abel
  have ha (x : G) : J (E x) x = 0 := by
    rw [he, hk.alternating, hk.skew (T x)]
    abel
  obtain ⟨D,hd,hcard⟩ := small_difference J K hj hk E ha
  have hu (x y : G) : K ((T+D) x) y + K x ((T+D) y) = K x y := by
    rw [AddMonoidHom.add_apply, AddMonoidHom.add_apply, map_add K, AddMonoidHom.add_apply,
      map_add, add_add_add_comm, hd, he]
    abel
  refine ⟨T+D, hu, le_antisymm ?_ ?_⟩
  · rwa [add_sub_cancel_left]
  · let ψ : AddChar UnitAddCircle ℂ := Circle.coeHom.compAddChar AddCircle.toCircle_addChar
    have hi : Function.Injective ψ :=
      Subtype.coe_injective.comp (AddCircle.injective_toCircle one_ne_zero)
    exact commutator_bound ψ hi J hj.perfect.1 T (T+D) M ht hu

namespace GoodPair

variable {n k : ℕ} {H : Mat n} {M : Operator n}

theorem symplectic_first (h : GoodPair H M k) : Symplectic (angle H) :=
  ⟨fun x => by rw [angle_apply, h.alternating, map_zero], h.angle_first⟩

theorem symplectic_second (h : GoodPair H M k) : Symplectic ((angle H).comp M) :=
  ⟨fun x => by rw [AddMonoidHom.comp_apply, angle_apply, h.second, map_zero],
   h.angle_first.comp h.unit⟩

theorem symplectic_sum (h : GoodPair H M k) : Symplectic (angle H + (angle H).comp M) := by
  have he : angle H + (angle H).comp M =
      (angle H).comp (AddMonoidHom.id (Space n) + M) := by
    apply AddMonoidHom.ext
    intro x
    rw [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      AddMonoidHom.add_apply, AddMonoidHom.id_apply, map_add]
  refine ⟨?_, ?_⟩
  · intro x
    rw [AddMonoidHom.add_apply, AddMonoidHom.add_apply, h.symplectic_first.alternating,
      h.symplectic_second.alternating, add_zero]
  · rw [he]
    exact h.angle_first.comp h.sumUnit

theorem attaining (h : GoodPair H M k) {T : Operator n} (ht : StarEquation H T) :
    ∃ U : Operator n, SecondStar H M U ∧
      Nat.card (Set.range (U-T)) ^ 2 = Nat.card (Set.range (T.comp M - M.comp T)) := by
  have hta (x y) : angle H (T x) y + angle H x (T y) = angle H x y := by
    rw [angle_apply, angle_apply, angle_apply, ← map_add, ht]
  obtain ⟨U,hu,he⟩ :=
    exact_minimum (angle H) h.symplectic_first T M h.symplectic_second hta
  refine ⟨U,fun x y => ?_,he⟩
  apply ZMod.toAddCircle_injective
  rw [map_add]
  exact hu x y

end GoodPair

end FourAlgebra

end
