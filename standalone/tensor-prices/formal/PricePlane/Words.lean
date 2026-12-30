module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Type projection and controlled sorting

A word of a prescribed type can be sorted to a fixed reference word
by a permutation of the copies. Permutations can also be counted exactly
by recording the resulting word and the bijections on its fibers.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

open Fintype

variable {I H : Type*} [Fintype H] [DecidableEq I]

abbrev Slots (v : H → I) (i : I) := {x : H // v x = i}

def histogram (v : H → I) (i : I) : Fin (card H + 1) :=
  ⟨card (Slots v i), Nat.lt_succ_of_le (card_subtype_le _)⟩

abbrev Words (v : H → I) := {w : H → I // histogram w = histogram v}

def slotEquiv (v : H → I) (w : Words v) (i : I) : Slots v i ≃ Slots w.val i :=
  equivOfCardEq (congrArg Fin.val (congrFun w.property.symm i))

def sorting (v : H → I) (w : Words v) : Equiv.Perm H :=
  Equiv.ofFiberEquiv (slotEquiv v w)

theorem sorted (v : H → I) (w : Words v) (j : H) : w.val (sorting v w j) = v j :=
  Equiv.ofFiberEquiv_map (slotEquiv v w) j

abbrev Arrangements (v : H → I) :=
  Σ w : Words v, ∀ i, Slots v i ≃ Slots w.val i

def forget (v : H → I) (x : Arrangements v) : Equiv.Perm H :=
  Equiv.ofFiberEquiv x.snd

theorem forget_bijective (v : H → I) : Function.Bijective (forget v) := by
  constructor
  · rintro ⟨w,e⟩ ⟨z,f⟩ he
    change Equiv.ofFiberEquiv e = Equiv.ofFiberEquiv f at he
    have hw : w = z := by
      apply Subtype.ext
      funext a
      obtain ⟨b,rfl⟩ := (Equiv.ofFiberEquiv e).surjective a
      rw [Equiv.ofFiberEquiv_map e,he,Equiv.ofFiberEquiv_map f]
    subst z
    have heq : e = f := by
      funext i
      ext ⟨j,hj⟩
      subst i
      exact congrArg (fun p : Equiv.Perm H => p j) he
    rw [heq]
  · intro p
    let w : H → I := v ∘ p.symm
    let e : ∀ i, Slots v i ≃ Slots w i := fun i =>
      Equiv.subtypeEquiv p (fun j => by simp [w])
    have hw : histogram w = histogram v := by
      funext i
      exact Fin.ext (card_congr (e i)).symm
    refine ⟨⟨⟨w,hw⟩,e⟩,?_⟩
    ext j
    rfl

variable [DecidableEq H] [Fintype I]

theorem word_count (v : H → I) :
    card (Words v) * (∏ i, (card (Slots v i)).factorial) = (card H).factorial := by
  have h := card_congr (Equiv.ofBijective _ (forget_bijective v))
  rw [card_sigma,card_perm] at h
  rw [← h,← smul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [card_pi]
  exact Finset.prod_congr rfl fun i _ => (card_equiv (slotEquiv v w i)).symm

omit [DecidableEq H] in
theorem slot_sum (v : H → I) : ∑ i, card (Slots v i) = card H := by
  simpa only [card_sigma] using card_congr (Equiv.sigmaFiberEquiv v)

end PhasePrices.Plane
