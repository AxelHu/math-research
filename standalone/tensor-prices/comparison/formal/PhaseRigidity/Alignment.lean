module

public import PhaseRigidity.Extract
public import PhaseRigidity.Choose

@[expose] public section

/-!
# From grouped alphabet permutations to a scalar alignment

Only the source needs to be partitioned into connected components.
The target can be a single vector space with arbitrary labeled columns.
-/

noncomputable section

namespace PhaseRigidity

open Matrix

variable {p : ℕ} [Fact p.Prime]
variable {V I : Type*} {J X : V → Type*}
variable [∀ v, AddCommGroup (X v)] [∀ v, Module (ZMod p) (X v)]
variable (L : ∀ v, J v → X v →ₗ[ZMod p] ZMod p)


variable {Y : Type*} [AddCommGroup Y] [Module (ZMod p) Y]
variable (M : Sigma J → Y →ₗ[ZMod p] ZMod p)

structure Alignment where
  input : (∀ v, X v) ≃ₗ[ZMod p] Y
  scale : Sigma J → ZMod p
  nonzero : ∀ j, scale j ≠ 0
  read : ∀ j x, M j (input x) = scale j * singleRead L j x

structure Change (I : Type*) where
  T : (I → ∀ v, X v) ≃ (I → Y)
  e : Sigma J → (I → ZMod p) → I → ZMod p
  zero : ∀ j, e j 0 = 0
  inj : ∀ j, Function.Injective (e j)
  law : ∀ j z, project M j (T z) = e j (columns L I j z)

def component (v : V) (j : J v) := M ⟨v,j⟩

variable {L M}

theorem Change.forces [Nonempty I] (d : Change L M I) (v : V) (j : J v) (C : Set (J v))
    (hf : PhaseDetection.Glue.Forces (L v) j C) :
    PhaseDetection.Glue.Forces (component M v) j C := by
  intro y hy
  obtain ⟨z,hz⟩ := d.T.surjective (fun _ => y)
  have h (l : J v) (hl : l ∈ C) : columns L I ⟨v,l⟩ z = 0 := by
    apply d.inj ⟨v,l⟩
    rw [← d.law,hz,d.zero]
    exact funext fun _ => hy l hl
  have he : columns L I ⟨v,j⟩ z = 0 :=
    funext fun i => hf (z i v) (fun l hl => congrFun (h l hl) i)
  have he' := d.law ⟨v,j⟩ z
  rw [he,d.zero,hz] at he'
  obtain ⟨i⟩ := ‹Nonempty I›
  exact congrFun he' i

variable [DecidableEq V]

def Change.branch (d : Change L M I) (v : V) (x : I → X v) := d.T (piece X v x)

theorem Change.decode [Nonempty I] (d : Change L M I) (v : V) :
    Decode (L v) (component M v) (d.branch v) (fun j => d.e ⟨v,j⟩) where
  zero j := d.zero ⟨v,j⟩
  inj j := d.inj ⟨v,j⟩
  law j x := (d.law ⟨v,j⟩ (piece X v x)).trans (congrArg _ (columns_piece L v j x))
  force := d.forces v

theorem Change.off (d : Change L M I) {v w : V} (h : w ≠ v) (j : J w)
    (x : I → X v) (i : I) : M ⟨w,j⟩ (d.branch v x i) = 0 := by
  have he := d.law ⟨w,j⟩ (piece X v x)
  rw [columns_piece_ne L h,d.zero] at he
  exact congrFun he i

variable [Nonempty I] [∀ v, Fintype (J v)]

theorem Change.extract (d : Change L M I) (hc : Configuration L) (v : V) :
    Extracted (L v) (component M v) (d.branch v) := by
  by_cases h : Thin L v
  · obtain ⟨j,hj⟩ := h
    exact (d.decode v).extract_thin (hc.connected v) hj (hc.nonzero v j)
  let := hc.labels v
  exact (d.decode v).extract_wired (hc.wiring h)

variable [Fintype V] [Fintype I] [DecidableEq I] [∀ v, Fintype (X v)] [Fintype Y]

theorem Change.align (d : Change L M I) (hc : Configuration L)
    (hm : Function.Injective (fun y j => M j y)) : Nonempty (Alignment L M) := by
  choose D c hn hk ho using fun v => d.extract hc v
  let u (x : ∀ v, X v) := ∑ v, D v (x v)
  let s (j : Sigma J) := c j.1 j.2
  have hs (j : Sigma J) : s j ≠ 0 := hn j.1 j.2
  have he (j : Sigma J) (x : ∀ v, X v) : M j (u x) = s j * singleRead L j x := by
    obtain ⟨w,j⟩ := j
    unfold u
    rw [map_sum,Finset.sum_eq_single w]
    · exact hk w j (x w)
    · intro v _ hv
      exact ho v (M ⟨w,j⟩) (d.off (Ne.symm hv) j) (x v)
    · simp
  have hcard : Fintype.card (∀ v, X v) = Fintype.card Y := by
    have hh := Fintype.card_congr d.T
    rw [Fintype.card_fun,Fintype.card_fun] at hh
    exact Nat.pow_left_injective Fintype.card_pos.ne' hh
  have hu : Function.Injective u := by
    intro x y h
    apply hc.sep.read
    funext j
    apply mul_left_cancel₀ (hs j)
    change s j * singleRead L j x = s j * singleRead L j y
    rw [← he,← he,h]
  let m : (∀ v, X v) →ₗ[ZMod p] Y :=
    { toFun := u
      map_add' := fun x y => hm (funext fun j => by
        simp only [map_add,he,singleRead,Pi.add_apply,mul_add])
      map_smul' := fun a x => hm (funext fun j => by
        simp only [RingHom.id_apply,map_smul,he,singleRead,Pi.smul_apply,smul_eq_mul]
        ring) }
  exact ⟨LinearEquiv.ofBijective m ((Fintype.bijective_iff_injective_and_card u).mpr
    ⟨hu,hcard⟩),s,hs,he⟩

end PhaseRigidity
