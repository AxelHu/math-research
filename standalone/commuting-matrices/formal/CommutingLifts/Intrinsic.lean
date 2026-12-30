module
public import CommutingLifts.Divided

/-!
# Restriction of the divided Hessian to a cyclic module
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Jets

open Matrix
variable {I R K : Type*} [CommRing R] [Field K] [Fintype I] {f : R →+* K}

lemma equations_sum (A U : Triple I R) :
    equations (A+U) = equations A + deriv A U + equations U := by
  have hc (A B X Y : Matrix I I R) :
      commutator (A+X) (B+Y) = commutator A B + cross A B X Y + commutator X Y := by
    simp only [cross,commutator,mul_add,add_mul]
    abel
  simp only [equations,deriv,Prod.fst_add,Prod.snd_add,hc,Prod.mk_add_mk]

lemma equations_scale (U : Triple I R) (a : R) :
    equations (a • U) = (a*a) • equations U := by
  simp only [equations,commutator,Prod.smul_fst,Prod.smul_snd,smul_mul_assoc,
    mul_smul_comm,smul_smul,smul_sub,Prod.smul_mk]

variable {A B U : Triple I R} {V E F : Triple I K}

lemma ErrorAt.shift (h : ErrorAt f A V E) (U : Triple I R) :
    ErrorAt f (A+(2 : R) • U) V (E+deriv (project f U) V) := by
  obtain ⟨X,H,rfl,hx,rfl⟩ := h
  refine ⟨X,H+deriv U X,rfl,?_,?_⟩
  · rw [deriv_flip,deriv_sum,deriv_smul,deriv_flip X A,deriv_flip X U,hx,smul_add]
  · rw [proj_add,proj_deriv]

lemma ErrorAt.scale {P : Matrix I I R} (hp : central A P) (h : ErrorAt f A V E) :
    ErrorAt f A (left (P.map f) V) (left (P.map f) E) := by
  obtain ⟨X,H,rfl,hx,rfl⟩ := h
  have hl (Z : Triple I R) :
      project f (left P Z) = left (P.map f) (project f Z) := by
    simp only [project,left,Matrix.map_mul]
  refine ⟨left P X,left P H,hl X,?_,hl H⟩
  rw [deriv_left A X hp,hx]
  simp only [left,Prod.smul_fst,Prod.smul_snd,mul_smul_comm,Prod.smul_mk]

variable [CharP K 2]

theorem shift_tangent (hf : Double f) (ha : IsCommuting A)
    (hb : IsCommuting (A+(2 : R) • U)) :
    deriv (project f A) (project f U) = 0 := by
  have he := equations_zero hb
  rw [equations_sum,equations_zero ha,zero_add,deriv_smul,equations_scale,
    hf.toThickening.four,zero_smul,add_zero] at he
  have hx : (2 : R) • deriv A U = (2 : R) • (0 : Triple I R) := by rw [smul_zero,he]
  rw [hf.double_project,proj_zero] at hx
  rwa [proj_deriv]

omit [Fintype I] [CharP K 2] in
lemma shift_exists (hf : Double f) (hab : project f A = project f B) :
    ∃ U, B = A+(2 : R) • U := by
  obtain ⟨U,h⟩ := hf.split (A := B-A) (by rw [proj_sub,hab,sub_self])
  exact ⟨U,by rw [← h,add_sub_cancel]⟩

theorem intrinsic (hf : Double f) (ha : IsCommuting A) (hb : IsCommuting B)
    (hab : project f A = project f B) (hv : deriv (project f A) V = 0)
    {M N P Q : Matrix I I K} (hm : prolong (project f A) V M P)
    (hn : prolong (project f A) V N Q) (hc : Commute M N)
    (he : ErrorAt f A (left N V) E) (hg : ErrorAt f B (left N V) F) :
    pair (left M V) E = pair (left M V) F := by
  obtain ⟨U,rfl⟩ := shift_exists hf hab
  have hu := shift_tangent hf ha hb
  have hk := left_tangent hm.1 hv
  rw [hab] at hk
  rw [independent hf hg (he.shift U) hk,pair_add,twist_block hm hn hc hv hu,add_zero]

end Jets

end
end CommutingLifts
