module

public import FourSupport.Reduced

@[expose] public section

/-!
# Covariance of the reduced operator

A winning joint operator fixes the shared ray and hence the one-site
reduction. Since every question at every site can be asked, all local
observables commute with that site's reduction.
-/

noncomputable section

namespace FourSupport

open FourGame FourReverse Finset
open scoped InnerProductSpace ComplexConjugate

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem intertwine (i : I) (U : I → Operator X) (A B : Operator X)
    (he : ∀ v, U i (A v) = B (U i v)) (ψ : Space (I → X)) :
    jointOp U (atPlayer i A ψ) = atPlayer i B (jointOp U ψ) := by
  have heq : (jointOp U).comp (atPlayer i A) = (atPlayer i B).comp (jointOp U) := by
    apply op_ext
    intro x
    simp only [LinearMap.comp_apply,atPlayer,jointOp_ket,jointOp_product]
    apply congrArg pureTensor
    funext j
    by_cases h : j = i
    · subst j
      simp only [ite_true,he]
    simp only [ite_eq_right h,LinearMap.id_apply]
  exact LinearMap.congr_fun heq ψ

theorem joint_involutive {U : I → Operator X} (hi : ∀ j, Function.Involutive (U j)) :
    Function.Involutive (jointOp U) := by
  have he : (jointOp U).comp (jointOp U) = LinearMap.id := by
    apply op_ext
    intro x
    rw [LinearMap.comp_apply,jointOp_ket,jointOp_product,LinearMap.id_apply]
    exact (congrArg pureTensor (funext fun j => hi j (ket (x j)))).trans (pureTensor_ket x)
  exact fun v => LinearMap.congr_fun he v

theorem reduced_preserved (i : I) {U : I → Operator X} {ψ : Space (I → X)}
    (hs : ∀ j, (U j).IsSymmetric) (hi : ∀ j, Function.Involutive (U j))
    {z : ℂ} (hz : ‖z‖ = 1) (hψ : jointOp U ψ = z • ψ) (v u : Space X) :
    ⟪U i u,reduced i ψ (U i v)⟫_ℂ = ⟪u,reduced i ψ v⟫_ℂ := by
  let A := outer v u
  let B := outer (U i v) (U i u)
  have he (w : Space X) : U i (A w) = B (U i w) := by
    unfold A B
    rw [outer_apply,outer_apply,hs i,hi i w,map_smul]
  have hin (x y : Space (I → X)) :
      ⟪jointOp U x,jointOp U y⟫_ℂ = ⟪x,y⟫_ℂ := by
    rw [jointOp_symmetric U hs,joint_involutive hi y]
  rw [reduced_inner,reduced_inner,← hin ψ (atPlayer i A ψ),
    intertwine i U A B he,hψ,map_smul,inner_smul_left,inner_smul_right,← mul_assoc,
    mul_comm (conj z),Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,
    Complex.ofReal_one,one_mul]

theorem reduced_commutes (i : I) {U : I → Operator X} {ψ : Space (I → X)}
    (hs : ∀ j, (U j).IsSymmetric) (hi : ∀ j, Function.Involutive (U j))
    {z : ℂ} (hz : ‖z‖ = 1) (hψ : jointOp U ψ = z • ψ) :
    Function.Commute (reduced i ψ) (U i) := by
  intro v
  apply ext_inner_left ℂ
  intro u
  have he := reduced_preserved i hs hi hz hψ v (U i u)
  rw [hi i u,hs i] at he
  exact he

variable {G : Type*} [AddCommGroup G] {D : Diagonal G}
    {s : G × G → Angle} {A : I → G → Operator X} {ψ : Space (I → X)}

def Wins (D : Diagonal G) (s : G × G → Angle) (A : I → G → Operator X)
    (ψ : Space (I → X)) : Prop :=
  ∀ z : G × G, jointOp (fun j => A j (D.questions j z)) ψ = cis (s z) • ψ

theorem question_onto [Finite G] (D : Diagonal G) (i : I) :
    Function.Surjective (D.questions i) := by
  intro a
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨z,hz,_⟩ := can_ask D i j hj.symm a 0
  exact ⟨z,hz⟩

theorem local_commutes [Finite G]
    (hA : ∀ j x, (A j x).IsSymmetric ∧ Function.Involutive (A j x))
    (hw : Wins D s A ψ) (i : I) (a : G) :
    Function.Commute (reduced i ψ) (A i a) := by
  obtain ⟨z,rfl⟩ := question_onto D i a
  exact reduced_commutes i (U := fun j => A j (D.questions j z)) (ψ := ψ)
    (fun j => (hA j _).1) (fun j => (hA j _).2)
    (cis_norm (s z)) (hw z)

end FourSupport
