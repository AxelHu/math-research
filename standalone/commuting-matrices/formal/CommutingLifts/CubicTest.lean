module
public import CommutingLifts.CenterLift

/-!
# The divided pairing on specializations of relative first jets
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Jets

open Matrix Polynomial Cut

variable {I K : Type*} [Field K] [Fintype I] {e : ℕ}
variable {f : (W K)[X]} {u : (WTwo 2 K)ˣ}

lemma adjust_base {A H : Triple I (W K)[X]} (ha : equations A = f • H)
    (U : Triple I (W K)[X]) :
    equations (A + f • U) = f • (H + deriv A U + f • equations U) := by
  rw [equations_sum,ha,deriv_smul,equations_scale,smul_add,smul_add,smul_smul]

lemma adjust_vector {A V Y : Triple I (W K)[X]} (hv : deriv A V = f • Y)
    (U : Triple I (W K)[X]) :
    deriv (A + f • U) V = f • (Y + deriv U V) := by
  rw [deriv_flip,deriv_sum,deriv_smul,deriv_flip V A,hv,deriv_flip V U,smul_add]

lemma central_product {T : Triple I K} (ht : IsCommuting T) :
    central T (T.1*T.2.1*T.2.2) :=
  ⟨((Commute.refl _).mul_right ht.2.2).mul_right ht.2.1.symm,
    (ht.2.2.symm.mul_right (Commute.refl _)).mul_right ht.1,
    (ht.2.1.mul_right ht.1.symm).mul_right (Commute.refl _)⟩

variable [CharP K 2]

/-- The residual cubic pairing must be zero for *every* commuting lift B,
and for every representative of the divided error at B. -/
theorem residual_cubic (hp : ∀ a : K, IsSquare a) (he : 0 < e)
    (hf : Prime f) (hs : ¬ f ∣ derivative f) (hm : modPoly K f = X^e)
    (hu : atZero K f = 2*u.val)
    {A V H Y : Triple I (W K)[X]} (ha : equations A = f • H) (hv : deriv A V = f • Y)
    {B : Triple I (WTwo 2 K)} (hb : IsCommuting B)
    (ht : project (residue 2 K) B = project (special K) A)
    {E : Triple I K} (hx : ErrorAt (residue 2 K) B (project (special K) V) E) :
    let T := project (special K) A
    pair (left (T.1*T.2.1*T.2.2) (project (special K) V)) E = 0 := by
  obtain ⟨U,hU⟩ := prescribe hp hu ht
  have hk := adjust_base ha U
  have hz := adjust_vector hv U
  have hn := normalized hp hu hk (by rw [hU]; exact hb)
  have hw := ramified he hf hs hm hk hz hn
  have ht' : project (special K) (A+f • U) = project (special K) A := by
    rw [← center_project,hU,ht]
  dsimp only at hw ⊢
  rw [ht'] at hw
  have hi : ErrorAt (residue 2 K) B (project (special K) V)
      ((residue 2 K u.val) • project (special K) (Y + deriv U V)) := by
    refine ⟨project (atZero K) V,u.val • project (atZero K) (Y+deriv U V),center_project _,?_,?_⟩
    · rw [← hU,proj_deriv,hz,proj_smul,hu,mul_smul]
    · rw [proj_smul,center_project]
  have hl := left_tangent (central_product (project_commuting _ hb)) hx.tangent
  rw [ht] at hl
  have hl' := hl
  conv_lhs at hl' => lhs; rw [← ht]
  rw [independent (witt_double hp) hx hi hl',pair_smul,hw,mul_zero]

end Jets

end
end CommutingLifts
