module

public import PhaseRigidity.Alignment
public import PhaseRigidity.Bijection
public import PhaseRigidity.Equivalence

@[expose] public section

/-!
# Exact local-unitary comparison of two different codes

A scalar alignment is recovered from any successful positive copy count.
Once an alignment is available, any such choice can be used to pull the
target phase back to the source. No matching of component partitions on
the two sides is assumed.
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

open PhaseDetection.Tensor

variable (q : CirclePhase p (∀ v, X v)) (r : CirclePhase p Y)

def targetParties := repeatRead (readout M)

def targetAmplitude (y : Y) := ray (r.value y)

variable {L M}

namespace Alignment

variable (a : Alignment L M)

def back := r.pull a.input.toLinearMap

def data (I : Type*) := (Equiv.refl I).arrowCongr a.input.toEquiv

def alphabet (I : Type*) (j : Sigma J × Bool) : (I → ZMod p) ≃ (I → ZMod p) :=
  Equiv.smulRight (a.nonzero j.1)

theorem letters (j : Sigma J × Bool) (x : I → ∀ v, X v) :
    groupedRead I (targetParties M) j (a.data I x) =
      a.alphabet I j (groupedRead I (parties L) j x) :=
  funext fun i => a.read j.1 (x i)

end Alignment

variable (L M)
variable [Fintype V] [∀ v, Fintype (J v)] [Fintype I]

abbrev TwoCodes (I : Type*) [Fintype I] :=
  Bijection (groupedRead I (parties L)) (groupedRead I (targetParties M))
    (groupedWeight I (amplitude q)) (groupedWeight I (targetAmplitude r))

def TwoCodes.center (m : TwoCodes L M q r I) : Change L M I where
  T := m.perm.trans (Equiv.subRight (m.perm 0))
  e j t := m.localPerm (j,true) t - m.localPerm (j,true) 0
  zero _ := sub_self _
  inj j _ _ h := (m.localPerm (j,true)).injective (sub_left_inj.mp h)
  law j x := by
    have he (z : I → ∀ v, X v) :
        project M j (m.perm z) = m.localPerm (j,true) (columns L I j z) :=
      m.read (j,true) z
    have h : project M j (m.perm x - m.perm 0) =
        project M j (m.perm x) - project M j (m.perm 0) := by
      ext i
      simp [project]
    rw [he,he,columns_zero] at h
    exact h

theorem transport_certificate (a : Alignment L M) :
    Nonempty (TwoCodes L M q r I) ↔ Nonempty (Certificate L q (a.back r) I) := by
  constructor
  · rintro ⟨m⟩
    exact ⟨m.restrict (a.data I) (a.alphabet I) a.letters⟩
  rintro ⟨m⟩
  exact ⟨Bijection.extend (a.data I) (a.alphabet I) a.letters m⟩

variable [DecidableEq V] [∀ v, Fintype (X v)] [Fintype Y] [DecidableEq I]

/-- The tensors may start with different cardinalities and normalizations.
A successful transfer is allowed up to a nonzero global scalar. -/
def Projective (I : Type*) [Fintype I] [DecidableEq I] : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ Transfer (groupedRead I (parties L)) (groupedRead I (targetParties M))
    (groupedWeight I (amplitude q)) (groupedWeight I (targetAmplitude r)) c

variable [Nonempty V]

theorem projective_iff_certificate (hc : Configuration L)
    (hm : Function.Injective (fun y j => M j y)) :
    Projective L M q r I ↔ Nonempty (TwoCodes L M q r I) := by
  constructor
  · rintro ⟨c,hc',h⟩
    obtain ⟨v⟩ := ‹Nonempty V›
    let : Nonempty (Sigma J) := ⟨⟨v,(hc.labels v).some⟩⟩
    have htarget : Function.Injective (word (project M (I := I))) := by
      intro x y he
      funext i
      exact hm (funext fun j => congrFun (congrFun he j) i)
    apply Transfer.bijection (R := columns L I) (S := project M) h hc'
      (columns_injective L hc.sep) htarget
    · intro x
      simp [groupedWeight,norm_prod,amplitude,ray_norm]
    intro y
    simp [groupedWeight,norm_prod,targetAmplitude,ray_norm]
  rintro ⟨m⟩
  exact ⟨1,one_ne_zero,m.transfer⟩

theorem projective_iff_aligned (hc : Configuration L)
    (hm : Function.Injective (fun y j => M j y)) (a : Alignment L M) :
    Projective L M q r I ↔ Equivalent L q (a.back r) I := by
  rw [projective_iff_certificate L M q r hc hm,transport_certificate L M q r a,
    equivalent_iff_certificate _ _ _ hc.sep]

theorem projective_alignment [Nonempty I] (hc : Configuration L)
    (hm : Function.Injective (fun y j => M j y)) (h : Projective L M q r I) :
    Nonempty (Alignment L M) := by
  obtain ⟨m⟩ := (projective_iff_certificate L M q r hc hm).mp h
  exact (TwoCodes.center L M q r m).align hc hm

theorem projective_iff [Nonempty I] (hc : Configuration L)
    (hm : Function.Injective (fun y j => M j y)) :
    Projective L M q r I ↔
      ∃ a : Alignment L M, (phaseData L q (a.back r)).Proportional ∧
        (phaseData L q (a.back r)).graph.Balanced ∧
        (Even (Fintype.card I) ∨ (phaseData L q (a.back r)).graph.OddSquare) := by
  have hh (a : Alignment L M) :=
    (projective_iff_aligned L M q r (I := I) hc hm a).trans (equivalent_iff L q (a.back r) hc)
  constructor
  · intro h
    obtain ⟨a⟩ := projective_alignment L M q r hc hm h
    exact ⟨a,(hh a).mp h⟩
  rintro ⟨a,h⟩
  exact (hh a).mpr h

end PhaseRigidity
