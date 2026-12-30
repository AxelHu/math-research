module

public import FourReverse.Linear

@[expose] public section

noncomputable section

namespace FourReverse

open FourGame


open FourClasses

variable {X G : Type*} [Fintype X] [DecidableEq X] [AddCommGroup G]
  {D : Diagonal G} {s : G × G → Angle}

/-- Extend a local operator by identities on the other tensor factors. -/
def atPlayer (i : I) (A : Operator X) : Operator (I → X) :=
  jointOp (fun j => if j = i then A else LinearMap.id)

lemma at_involutive (i : I) {A : Operator X} (h : Function.Involutive A) :
    Function.Involutive (atPlayer i A) := by
  have he : (atPlayer i A).comp (atPlayer i A) = LinearMap.id := by
    apply op_ext
    intro x
    rw [LinearMap.comp_apply, atPlayer, jointOp_ket, jointOp_product, LinearMap.id_apply]
    apply Eq.trans _ (pureTensor_ket x)
    apply congrArg pureTensor
    funext j
    by_cases hj : j = i
    · simpa [hj] using h (ket (x i))
    simp [hj]
  intro x
  exact LinearMap.congr_fun he x

lemma at_commute {i j : I} (hij : i ≠ j) (A B : Operator X) :
    Function.Commute (atPlayer i A) (atPlayer j B) := by
  have he : (atPlayer i A).comp (atPlayer j B) = (atPlayer j B).comp (atPlayer i A) := by
    apply op_ext
    intro x
    simp only [LinearMap.comp_apply, atPlayer, jointOp_ket, jointOp_product]
    apply congrArg pureTensor
    funext k
    by_cases hk : k = i
    · subst k
      simp [hij]
    simp [hk]
  exact fun x => LinearMap.congr_fun he x

lemma at_product (A : I → Operator X) (v : Space (I → X)) :
    atPlayer 0 (A 0) (atPlayer 1 (A 1) (atPlayer 2 (A 2) (atPlayer 3 (A 3) v))) =
      jointOp A v := by
  have he : (atPlayer 0 (A 0)).comp ((atPlayer 1 (A 1)).comp
      ((atPlayer 2 (A 2)).comp (atPlayer 3 (A 3)))) = jointOp A := by
    apply op_ext
    intro x
    simp only [LinearMap.comp_apply, atPlayer, jointOp_ket, jointOp_product]
    apply congrArg pureTensor
    funext i
    fin_cases i <;> simp
  exact LinearMap.congr_fun he v

theorem commuting_of_tensor
    (h : PerfectFor X D.questions fun x => cis (s x)) :
    CommutingEigen D s (Space (I → X)) := by
  obtain ⟨_,A,ψ,hψ,hA,hw⟩ := h
  have hn : ψ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hψ
    exact zero_ne_one hψ
  refine ⟨ψ,fun i x => atPlayer i (A i x),hn,fun i x =>
    at_involutive i (hA i x).2,fun _ _ hij _ _ => at_commute hij _ _,?_⟩
  intro z
  exact (at_product (fun i => A i (D.questions i z)) ψ).trans (hw z).1

/-- A binary target has a perfect finite strategy precisely when it
belongs to one of the alternating classes. The basis type on the left
may include redundant dimensions. -/
theorem tensor_iff [Fintype G] (hs : ∀ x, s x + s x = 0) :
    (∃ d : ℕ, PerfectFor (Bool × Fin d) D.questions fun x => cis (s x)) ↔
      ∃ A, Represents D A s := by
  constructor
  · rintro ⟨d,hd⟩
    exact of_commuting (commuting_of_tensor hd)
  rintro ⟨A,hA⟩
  exact ⟨_,hA.optimal hs⟩

end FourReverse
