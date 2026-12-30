module
public import ChainComparison.Layer
public import ChainComparison.Digit

/-!
# Lifting a residue basis over a ring of length three
-/

@[expose] public section

namespace PhasePrices.ChainComparison
noncomputable section

namespace Triple
variable {R k I J : Type*} [CommRing R] [Field k]


variable {D : RingData R k} {A : Mat R J I} {B : (J → k) ≃ₗ[k] (I → k)}

lemma lift_inj (h : ∀ x, bar D (A x) = B (bar D x)) : Function.Injective A := by
  have step (x : J → R) (hx : D.π ^ 2 • A x = 0) : ∃ y, x = D.π • y := by
    have hm : D.π ^ 2 • A x = D.π ^ 2 • (0 : I → R) := by rw [hx,smul_zero]
    have hh := (soc_smul D).mp hm
    rw [h,bar_zero] at hh
    exact (bar_ker D).mp (B.injective (hh.trans (map_zero _).symm))
  intro x y he
  apply sub_eq_zero.mp
  have hx : A (x-y) = 0 := by rw [map_sub,he,sub_self]
  obtain ⟨v,hv⟩ := step (x-y) (by rw [hx,smul_zero])
  rw [hv,map_smul] at hx
  obtain ⟨w,hw⟩ := step v (by rw [sq,mul_smul,hx,smul_zero])
  rw [hw,map_smul,smul_smul,← sq] at hx
  obtain ⟨u,hu⟩ := step w hx
  rw [hv,hw,hu,smul_smul D.π D.π u,← sq,cube_smul]

lemma lift_surj (h : ∀ x, bar D (A x) = B (bar D x)) : Function.Surjective A := by
  have step (x : I → R) : ∃ a b, x = A a + D.π • b := by
    obtain ⟨a,ha⟩ := bar_surj D (B.symm (bar D x))
    have hm : bar D (x - A a) = 0 := by rw [bar_sub,h,ha,B.apply_symm_apply,sub_self]
    obtain ⟨b,hb⟩ := (bar_ker D).mp hm
    exact ⟨a,b,by rw [← hb,add_sub_cancel]⟩
  intro x
  obtain ⟨a,y,hx⟩ := step x
  obtain ⟨b,z,hy⟩ := step y
  obtain ⟨c,w,hz⟩ := step z
  refine ⟨pack D a b c,?_⟩
  rw [hx,hy,hz,smul_add,smul_smul,← sq,smul_add,smul_smul,← pow_succ,D.cube,
    zero_smul,add_zero,pack,map_add,map_add,map_smul,map_smul,add_assoc]

variable (D) [Fintype J]

abbrev extend (x : J → I → R) : Mat R J I := (Pi.basisFun R J).constr R x

lemma extend_eq (x : J → I → R) (v : J → R) : extend x v = ∑ j, v j • x j := by
  have h : ∑ j, v j • Pi.basisFun R J j = v := by
    simpa only [Pi.basisFun_repr] using (Pi.basisFun R J).sum_repr v
  calc
    _ = extend x (∑ j, v j • Pi.basisFun R J j) := by rw [h]
    _ = _ := by simp only [map_sum,map_smul,extend,Module.Basis.constr_basis]

lemma extend_res (x : J → I → R) (v : J → R) :
    bar D (extend x v) = extend (fun j => bar D (x j)) (bar D v) := by
  ext i
  simp only [extend_eq,bar,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul]

lemma extend_maps {U : Set J} {Y : Submodule R (I → R)} {x : J → I → R}
    (hx : ∀ j ∈ U, x j ∈ Y) : coord R U ≤ Y.comap (extend x) := by
  intro a ha
  change extend x a ∈ Y
  rw [extend_eq]
  apply Y.sum_mem
  intro j _
  by_cases hj : j ∈ U
  · exact Y.smul_mem _ (hx j hj)
  · rw [ha j hj,zero_smul];exact Y.zero_mem

lemma basis_lift {b : Module.Basis J k (I → k)} {x : J → I → R}
    (hx : ∀ j, bar D (x j) = b j) :
    ∃ A : (J → R) ≃ₗ[R] (I → R), A.toLinearMap = extend x ∧
      ∀ v, bar D (A v) = b.equivFun.symm (bar D v) := by
  have h v : bar D (extend x v) = b.equivFun.symm (bar D v) := by
    rw [extend_res,extend_eq,b.equivFun_symm_apply]
    simp only [hx]
  exact ⟨LinearEquiv.ofBijective _ ⟨lift_inj h,lift_surj h⟩,rfl,h⟩

end Triple

end
end PhasePrices.ChainComparison
