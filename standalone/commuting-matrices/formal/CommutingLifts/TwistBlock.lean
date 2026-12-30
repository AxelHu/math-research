module
public import CommutingLifts.TangentAction

/-!
# Independence of the choice of base lift on a cyclic module
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Jets

open Matrix

variable {I R : Type*} [CommRing R] [Fintype I]

private lemma expansion (F G X Y : Matrix I I R) (hc : Commute F G) :
    cross (F*X) (F*Y) (G*X) (G*Y) =
      F * cross X Y (G*X) (G*Y) + G * cross X Y (F*X) (F*Y) -
        (F * (G * commutator X Y) + F * (G * commutator X Y)) := by
  simp only [cross,commutator,mul_add,mul_sub,← mul_assoc,hc.eq]
  abel

lemma expansion_triple (F G : Matrix I I R) (V : Triple I R) (hc : Commute F G) :
    deriv (left F V) (left G V) =
      left F (deriv V (left G V)) + left G (deriv V (left F V)) -
        (left F (left G (equations V)) + left F (left G (equations V))) :=
  Prod.ext (expansion _ _ _ _ hc)
    (Prod.ext (expansion _ _ _ _ hc) (expansion _ _ _ _ hc))

variable [CharP R 2]

omit [Fintype I] in
private lemma double_zero (X : Triple I R) : X+X = 0 :=
  Prod.ext (matrix_twice X.1) (Prod.ext (matrix_twice X.2.1) (matrix_twice X.2.2))

private lemma polar_move {T V : Triple I R} {F Q : Matrix I I R} (h : prolong T V F Q)
    (hv : deriv T V = 0) :
    deriv V (left F V) = deriv T (left Q V) := by
  have hp := polar_left h hv
  rw [double_zero] at hp
  have hn := neg_eq_iff_add_eq_zero.mpr hp
  rwa [neg_eq_iff_add_eq_zero.mpr (double_zero _)] at hn

omit [CharP R 2] in
lemma pair_add (X Y Z : Triple I R) : pair X (Y+Z) = pair X Y + pair X Z := by
  simp only [pair,Prod.fst_add,Prod.snd_add,mul_add,trace_add]
  ac_rfl

/-- On an entire polynomial family of tangent directions the change
of the base lift is invisible to the symmetric pairing. -/
theorem twist_block {T V U : Triple I R} {F G P Q : Matrix I I R}
    (hf : prolong T V F P) (hg : prolong T V G Q) (hc : Commute F G)
    (hv : deriv T V = 0) (hu : deriv T U = 0) :
    pair (left F V) (deriv U (left G V)) = 0 := by
  rw [deriv_flip U,trilinear,expansion_triple _ _ _ hc,double_zero,sub_zero,
    polar_move hg hv,polar_move hf hv,← deriv_left _ _ hf.1,← deriv_left _ _ hg.1,
    pair_add,pair_image hu,pair_image hu,zero_add]

section Powers
omit [CharP R 2]

private lemma cross_product (A X F G P Q : Matrix I I R)
    (f : Commute A F) (g : Commute A G)
    (hf : cross A F X P = 0) (hg : cross A G X Q = 0) :
    cross A (F*G) X (P*G+F*Q) = 0 := by
  suffices cross A (F*G) X (P*G+F*Q) = cross A F X P * G + F * cross A G X Q by
    rw [this,hf,hg,zero_mul,mul_zero,add_zero]
  simp only [cross,commutator,add_mul,mul_add,mul_sub,sub_mul,← mul_assoc,f.eq]
  rw [mul_assoc P A G,g.eq,← mul_assoc]
  abel

lemma prolong_mul {T V : Triple I R} {F G P Q : Matrix I I R}
    (hf : prolong T V F P) (hg : prolong T V G Q) :
    prolong T V (F*G) (P*G+F*Q) := by
  obtain ⟨⟨fa,fb,fc⟩,f1,f2,f3⟩ := hf
  obtain ⟨⟨ga,gb,gc⟩,g1,g2,g3⟩ := hg
  exact ⟨⟨fa.mul_right ga,fb.mul_right gb,fc.mul_right gc⟩,
    cross_product _ _ _ _ _ _ fa ga f1 g1,cross_product _ _ _ _ _ _ fb gb f2 g2,
    cross_product _ _ _ _ _ _ fc gc f3 g3⟩

lemma prolong_first {T V : Triple I R} (ht : IsCommuting T) (hv : deriv T V = 0) :
    prolong T V T.1 V.1 := by
  refine ⟨⟨Commute.refl _,ht.2.2.symm,ht.2.1⟩,?_,?_,congrArg (fun p => p.2.1) hv⟩
  · unfold cross commutator
    abel
  · have h : cross T.1 T.2.1 V.1 V.2.1 = 0 := congrArg (fun p => p.2.2) hv
    rw [← neg_zero,← h]
    unfold cross commutator
    abel

lemma prolong_power [DecidableEq I] {T V : Triple I R} (ht : IsCommuting T)
    (hv : deriv T V = 0) (i : ℕ) : ∃ Q, prolong T V (T.1 ^ i) Q := by
  induction i with
  | zero =>
    refine ⟨0,?_⟩
    simp [prolong,central,cross,commutator]
  | succ i ih =>
    obtain ⟨P,hp⟩ := ih
    rw [pow_succ]
    exact ⟨_,prolong_mul hp (prolong_first ht hv)⟩

end Powers

theorem twist_powers [DecidableEq I] {T V U : Triple I R} (ht : IsCommuting T)
    (hv : deriv T V = 0) (hu : deriv T U = 0) (i j : ℕ) :
    pair (left (T.1 ^ i) V) (deriv U (left (T.1 ^ j) V)) = 0 := by
  obtain ⟨P,hp⟩ := prolong_power ht hv i
  obtain ⟨Q,hq⟩ := prolong_power ht hv j
  exact twist_block hp hq (Commute.pow_pow (Commute.refl _) _ _) hv hu

end Jets

end
end CommutingLifts
