module
public import CommutingLifts.WittJets
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# An obstruction along a separable prime equation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Jets

open Matrix Polynomial

variable {I D R : Type*} [CommRing D] [CommRing R] [Fintype I]

private lemma diff_prod (A B : Matrix I I D[X]) :
    (A*B).map derivative = A.map derivative * B + A * B.map derivative := by
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,Matrix.add_apply,derivative_sum,
    derivative_mul,Finset.sum_add_distrib]

private lemma diff_comm (A B : Matrix I I D[X]) :
    (commutator A B).map derivative = cross A B (A.map derivative) (B.map derivative) := by
  rw [commutator,Matrix.map_sub _ (map_sub _),diff_prod,diff_prod]
  unfold cross commutator
  abel

lemma diff_equations (A : Triple I D[X]) :
    project derivative (equations A) = deriv A (project derivative A) :=
  Prod.ext (diff_comm _ _) (Prod.ext (diff_comm _ _) (diff_comm _ _))

omit [Fintype I] in
lemma diff_smul (f : D[X]) (A : Triple I D[X]) :
    project derivative (f • A) = derivative f • A + f • project derivative A := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext i j <;>
    simp only [project,Prod.smul_fst,Prod.smul_snd,Matrix.map_apply,Matrix.smul_apply,
      Prod.fst_add,Prod.snd_add,Matrix.add_apply,smul_eq_mul,derivative_mul]

/-- A first jet along the prime equation f = 0 makes the contraction
of the lifted equation with the lifted vector vanish to second order. -/
theorem square_divides {f : D[X]} (hf : Prime f) (hs : ¬ f ∣ derivative f)
    {A V H Y : Triple I D[X]} (ha : equations A = f • H) (hv : deriv A V = f • Y) :
    f^2 ∣ pair V (equations A) := by
  have hd : deriv A (project derivative A) = derivative f • H + f • project derivative H := by
    rw [← diff_equations,ha,diff_smul]
  have ht := congrArg (pair V) hd
  rw [trilinear,deriv_flip V A,hv,pair_add,pair_smul,pair_smul,pair_smul] at ht
  have h : f ∣ derivative f * pair V H := by
    refine ⟨pair (project derivative A) Y - pair V (project derivative H),?_⟩
    rw [mul_sub,ht,add_sub_cancel_right]
  obtain ⟨z,hz⟩ := (hf.dvd_or_dvd h).resolve_left hs
  rw [ha,pair_smul,hz,sq,← mul_assoc]
  exact dvd_mul_right _ _

variable [CharP R 2] [LinearOrder I]

/-- Substitute into Witt vectors of any characteristic-two algebra
where the square of f dies. The three weights come from the three
matrix coordinates, in their original order. -/
theorem prime_weight {f : D[X]} (hf : Prime f) (hs : ¬ f ∣ derivative f)
    {A V H Y : Triple I D[X]} (ha : equations A = f • H) (hv : deriv A V = f • Y)
    (φ : D[X] →+* WTwo 2 R) (hφ : φ f ^ 2 = 0)
    {T U : Triple I R} (ht : project (residue 2 R) (project φ A) = T)
    (hu : project (residue 2 R) (project φ V) = U) (hc : IsCommuting T)
    {J : Ideal R} (hj : J*J = ⊥)
    (h₁ : WittCoordinates.Within J (deriv T U).1)
    (h₂ : WittCoordinates.Within J (deriv T U).2.1)
    (h₃ : WittCoordinates.Within J (deriv T U).2.2) :
    pair (left (T.1*T.2.1*T.2.2) U) (deriv T U) = 0 := by
  obtain ⟨b,hb⟩ := square_divides hf hs ha hv
  rw [← witt_weight hj ht hu hc h₁ h₂ h₃,proj_equations,proj_pair,hb,
    map_mul,map_pow,hφ,zero_mul,WittCoordinates.second_zero]

omit [CharP R 2] [LinearOrder I] in
lemma commuting_zero {T : Triple I R} (h : equations T = 0) : IsCommuting T :=
  ⟨sub_eq_zero.mp (congrArg Prod.fst h),sub_eq_zero.mp (congrArg (fun p => p.2.1) h),
    sub_eq_zero.mp (congrArg (fun p => p.2.2) h)⟩

omit [CharP R 2] [LinearOrder I] in
lemma proj_weight (ψ : D[X] →+* R) (A V Y : Triple I D[X]) :
    ψ (pair (left (A.1*A.2.1*A.2.2) V) Y) =
      pair (left ((project ψ A).1*(project ψ A).2.1*(project ψ A).2.2)
        (project ψ V)) (project ψ Y) := by
  rw [← proj_pair]
  simp only [project,left,Matrix.map_mul]

/-- In the application, the image of f in R generates the last nonzero
power of the maximal ideal. Its annihilator disappears after reduction. -/
theorem prime_obstruction {K : Type*} [CommRing K]
    {f : D[X]} (hf : Prime f) (hs : ¬ f ∣ derivative f)
    {A V H Y : Triple I D[X]} (ha : equations A = f • H) (hv : deriv A V = f • Y)
    (φ : D[X] →+* WTwo 2 R) (hφ : φ f ^ 2 = 0)
    (ψ : D[X] →+* R) (hψ : ψ = (residue 2 R).comp φ)
    (hc : ψ f • project ψ H = 0)
    (ρ : R →+* K) (hann : ∀ x, ψ f * x = 0 → ρ x = 0) :
    ρ (ψ (pair (left (A.1*A.2.1*A.2.2) V) Y)) = 0 := by
  have he : equations (project ψ A) = 0 := by rw [proj_equations,ha,proj_smul,hc]
  have hd : deriv (project ψ A) (project ψ V) = ψ f • project ψ Y := by
    rw [proj_deriv,hv,proj_smul]
  let J := Ideal.span {ψ f}
  have hj : J * J = ⊥ := by
    rw [show J = Ideal.span {ψ f} from rfl,Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_eq_bot,← sq,hψ,RingHom.comp_apply,← map_pow,hφ,map_zero]
  have hm (B : Matrix I I R) : WittCoordinates.Within J (ψ f • B) := by
    intro i j
    rw [Matrix.smul_apply,smul_eq_mul]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  have ht (W : Triple I D[X]) : project (residue 2 R) (project φ W) = project ψ W := by
    rw [hψ]
    rfl
  have h := prime_weight hf hs ha hv φ hφ (ht A) (ht V) (commuting_zero he) hj
    (by rw [hd]; exact hm _) (by rw [hd]; exact hm _) (by rw [hd]; exact hm _)
  rw [hd,pair_smul] at h
  rw [proj_weight]
  exact hann _ h

end Jets

end
end CommutingLifts
