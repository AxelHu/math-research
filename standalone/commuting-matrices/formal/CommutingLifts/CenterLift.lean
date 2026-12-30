module
public import CommutingLifts.Ramification
public import CommutingLifts.Intrinsic
public import CommutingLifts.WittTrace

/-!
# Changing representatives above the residual point
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Jets

open Matrix Polynomial WittCoordinates
variable {I K : Type*} [Field K] [CharP K 2] [Fintype I]

theorem witt_double (hs : ∀ a : K, IsSquare a) : Double (residue 2 K) where
  toThickening := witt_extension 2 K
  nz := by
    intro h
    have he := second_twice (1 : WTwo 2 K)
    rw [one_add_one_eq_two,h,second_zero,map_one,one_pow] at he
    exact zero_ne_one he
  ker x hx := by
    obtain ⟨b,hb⟩ := hs (second x)
    refine ⟨teich b,?_⟩
    apply WittCoordinates.ext
    · rw [hx,map_mul,map_ofNat,CharTwo.two_eq_zero,zero_mul]
    · rw [two_mul,second_twice,res_teich,hb,sq]

namespace Cut

variable (K)

def atZero : (W K)[X] →+* WTwo 2 K :=
  (WittVector.truncate 2).comp (evalRingHom 0)

omit [CharP K 2] in
lemma atZero_surj : Function.Surjective (atZero K) := by
  intro x
  refine ⟨C x.out,?_⟩
  change WittVector.truncate 2 (eval 0 (C x.out)) = x
  rw [eval_C]
  exact TruncatedWittVector.truncateFun_out x

omit [CharP K 2] in
lemma special_eq : special K = (residue 2 K).comp (atZero K) := by
  apply Polynomial.ringHom_ext
  · intro a
    change eval 0 ((C a).map WittVector.constantCoeff) =
      residue 2 K (WittVector.truncate 2 (eval 0 (C a)))
    rw [map_C,eval_C,eval_C]
    rfl
  · change eval 0 (Polynomial.map WittVector.constantCoeff X) =
      residue 2 K (WittVector.truncate 2 (eval 0 X))
    rw [map_X,eval_X,eval_X,map_zero,map_zero]

variable {K}

omit [CharP K 2] [Fintype I] in
lemma center_project (A : Triple I (W K)[X]) :
    project (residue 2 K) (project (atZero K) A) = project (special K) A := by
  rw [special_eq]
  rfl

omit [CharP K 2] [Fintype I] in
lemma lift_atZero (B : Triple I (WTwo 2 K)) : ∃ A, project (atZero K) A = B := by
  choose g hg using atZero_surj K
  refine ⟨project g B,Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;> exact Matrix.ext fun i j => hg _

variable {f : (W K)[X]} {u : (WTwo 2 K)ˣ}

omit [Fintype I] in
lemma prescribe (hs : ∀ a : K, IsSquare a) (hu : atZero K f = 2*u.val)
    {A : Triple I (W K)[X]} {B : Triple I (WTwo 2 K)}
    (h : project (residue 2 K) B = project (special K) A) :
    ∃ U, project (atZero K) (A + f • U) = B := by
  obtain ⟨Z,hz⟩ := shift_exists (witt_double hs) ((center_project A).trans h.symm)
  obtain ⟨U,hU⟩ := lift_atZero ((u⁻¹).val • Z)
  refine ⟨U,?_⟩
  rw [proj_add,proj_smul,hu,hU,smul_smul,mul_assoc,Units.mul_inv, mul_one,← hz]

lemma normalized (hs : ∀ a : K, IsSquare a) (hu : atZero K f = 2*u.val)
    {A H : Triple I (W K)[X]} (ha : equations A = f • H)
    (hc : IsCommuting (project (atZero K) A)) : project (special K) H = 0 := by
  have he := equations_zero hc
  rw [proj_equations,ha,proj_smul,hu,mul_smul] at he
  have hx : (2 : WTwo 2 K) • (u.val • project (atZero K) H) =
      (2 : WTwo 2 K) • (0 : Triple I (WTwo 2 K)) := by rwa [smul_zero]
  rw [(witt_double hs).double_project,proj_smul,center_project,proj_zero] at hx
  exact (smul_eq_zero.mp hx).resolve_left (u.isUnit.map (residue 2 K)).ne_zero

end Cut
end Jets

end
end CommutingLifts
