module
public import CommutingLifts.PrismArcsSplit

/-!
# The two base homologies and the four trivial defects
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PrismArcs

open Finset
open scoped Classical

variable {S : Type*} [CommRing S]

/-- The two exactness conditions on a regular pair. We do not require the
generated ideal to be proper. -/
structure RegularPair (a b : S) : Prop where
  first : ∀ z : S, a * z = 0 → z = 0
  second : ∀ g h : S, b * g = a * h → ∃ z, a * z = g ∧ b * z = h

def origin (a b : S) : Board S where
  A := a
  B := b
  x := 0
  y := 0
  quad := by simp
  left := by simp
  right := by simp

namespace RegularPair

variable {a b : S} (r : RegularPair a b)

def startVector (a b : S) : S →ₗ[S] ((origin a b).homology true S).hi where
  toFun z := ⟨(z,0),by simp [Board.hom_hi,Board.diff,origin]⟩
  map_add' := by intros; apply Subtype.ext; simp
  map_smul' := by intros; apply Subtype.ext; simp

def startClass (a b : S) :=
  ((origin a b).homology true S).cls.comp (startVector a b)

include r in
theorem first_onto : Function.Surjective (startClass a b) := by
  intro z
  obtain ⟨⟨⟨g,h⟩,hh⟩,rfl⟩ := ((origin a b).homology true S).onto z
  have he : a * h = 0 := by
    rw [Board.hom_hi] at hh
    simpa [origin,Board.diff] using congrArg Prod.fst hh
  obtain rfl := r.first h he
  exact ⟨g,rfl⟩

theorem first_kernel (a b : S) : (startClass a b).ker = corner a b := by
  ext z
  rw [LinearMap.mem_ker,startClass,LinearMap.comp_apply,Cell.exact,
    Board.hom_lo,corner,mem_both]
  change (∃ w, (origin a b).diff false w = (z,0)) ↔ _
  constructor
  · rintro ⟨⟨g,h⟩,hg⟩
    have e := congrArg Prod.fst hg
    simp [Board.diff,Board.V,origin] at e
    exact ⟨-h,g,by rw [← e]; ring⟩
  · rintro ⟨g,h,rfl⟩
    exact ⟨(h,-g),by simp [Board.diff,Board.V,origin,add_comm]⟩

def first_iso (r : RegularPair a b) :
    ((origin a b).homology true S).Space ≃ₗ[S] Residue a b :=
  ((startClass a b).quotKerEquivOfSurjective r.first_onto).symm.trans
    (Submodule.quotEquivOfEq _ _ (first_kernel a b))

include r in
theorem second_zero (z : ((origin a b).homology false S).Space) : z = 0 := by
  apply Cell.zero
  rintro ⟨g,h⟩ hgh
  rw [Board.hom_hi] at hgh
  have e : b * g = a * h := by
    apply sub_eq_zero.mp
    simpa [Board.diff,Board.V,origin] using congrArg Prod.fst hgh
  obtain ⟨w,rfl,rfl⟩ := r.second g h e
  rw [Board.hom_lo]
  exact ⟨(0,w),by simp [Board.diff,Board.V,origin]⟩

include r in
theorem first_center : Function.Surjective ((origin a b).centralMap S) := by
  intro z
  obtain ⟨t,rfl⟩ := r.first_onto z
  exact ⟨((origin a b).W S).cls ⟨t,by simp [Board.W_hi,origin]⟩,rfl⟩

end RegularPair

variable (a b : S)

theorem startT (z : ((origin a b).T S).Space) : z = 0 := by
  apply Cell.zero
  intro u hu
  obtain ⟨v,hv⟩ := (((origin a b).T_hi S _).mp hu).1
  have h : u = 0 := by simpa [origin] using hv.symm
  rw [h]
  exact Submodule.zero_mem _

theorem startL (z : ((origin a b).L S).Space) : z = 0 := by
  apply Cell.zero
  intro u hu
  obtain ⟨v,hv⟩ := (((origin a b).L_hi S _).mp hu).1
  have h : u = 0 := by simpa [Board.u,origin] using hv.symm
  rw [h]
  exact Submodule.zero_mem _

theorem startD (z : ((origin a b).D S).Space) : z = 0 := by
  apply Cell.zero
  intro u _
  rw [Board.D_lo]
  exact ⟨u,0,by simp [Board.u,origin],by simp,add_zero _⟩

theorem startK (z : ((origin a b).K S).Space) : z = 0 := by
  apply Cell.zero
  intro u _
  rw [Board.K_lo]
  exact ⟨u,0,0,0,by simp [origin],by simp,by simp,by simp,by simp⟩

end PrismArcs

end
end CommutingLifts
