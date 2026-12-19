import PeakFlat.Packing
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The Fourier normalization of the logarithmic entropy test:
each nonconstant signed mode has frequency away from zero. A
single positive measure with the stated low-pass property retains
exactly the constant term of the entire product. -/
noncomputable section
namespace PeakFlat.RieszOrthogonality
open Finset MeasureTheory Set Real Packing
open scoped ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V]

def signedLetter {n : ℕ} (ξ : ℕ→V) (σ : Fin n→Fin 3) (j : Fin n) : V :=
  if σ j=0 then 0 else if σ j=1 then ξ j else -ξ j

def signedFrequency {n : ℕ} (ξ : ℕ→V) (σ : Fin n→Fin 3) : V :=
  ∑ j,signedLetter ξ σ j

theorem signedFrequency_norm {n : ℕ} (ξ : ℕ→V)
    (hξ : ∀ k,4*‖ξ k‖≤‖ξ (k+1)‖) (h₀ : 4≤‖ξ 0‖)
    (σ : Fin n→Fin 3) (hσ : σ≠fun _=>0) : 1≤‖signedFrequency ξ σ‖ := by
  classical
  let P := Finset.univ.filter (fun i : Fin n=>σ i=1)
  let M := Finset.univ.filter (fun i : Fin n=>σ i=2)
  let p := P.image Fin.val
  let m := M.image Fin.val
  have hf (j : Fin n) : signedLetter ξ σ j =
      (if σ j=1 then ξ j else 0)-(if σ j=2 then ξ j else 0) := by
    have H : σ j=0 ∨ σ j=1 ∨ σ j=2 := by
      have Hv : ((σ j):ℕ)=0 ∨ ((σ j):ℕ)=1 ∨ ((σ j):ℕ)=2 := by omega
      rcases Hv with h|h|h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases H with h|h|h <;> simp [signedLetter,h]
  have hEq : signedFrequency ξ σ=position ξ p-position ξ m := by
    unfold signedFrequency position
    simp_rw [hf]
    rw [Finset.sum_sub_distrib,←Finset.sum_filter,←Finset.sum_filter]
    unfold p m
    rw [Finset.sum_image (fun _ _ _ _ h=>Fin.val_injective h),
      Finset.sum_image (fun _ _ _ _ h=>Fin.val_injective h)]
  have hne : p≠m := by
    intro H
    apply hσ
    funext i
    by_contra hi
    have H' : σ i=1 ∨ σ i=2 := by
      have hv : ((σ i):ℕ)≠0 := fun h=>hi (Fin.ext h)
      have E : ((σ i):ℕ)=1 ∨ ((σ i):ℕ)=2 := by omega
      exact E.imp (fun h=>Fin.ext h) (fun h=>Fin.ext h)
    have hpm : (i:ℕ)∈p ↔ σ i=1 := by
      simp only [p,P,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun ⟨j,hj,e⟩=>(Fin.val_injective e) ▸ hj,fun hj=>⟨i,hj,rfl⟩⟩
    have hmm : (i:ℕ)∈m ↔ σ i=2 := by
      simp only [m,M,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun ⟨j,hj,e⟩=>(Fin.val_injective e) ▸ hj,fun hj=>⟨i,hj,rfl⟩⟩
    rw [H] at hpm
    have e : σ i=1 ↔ σ i=2 := hpm.symm.trans hmm
    rcases H' with h|h
    · exact (show (1:Fin 3)≠2 by decide) (h.symm.trans (e.mp h))
    · exact (show (1:Fin 3)≠2 by decide) ((e.mpr h).symm.trans h)
  rw [hEq,←dist_eq_norm]
  exact separated_lacunary_positions ξ hξ h₀ p m hne

variable {X : Type*} [MeasurableSpace X]

def coefficientLetter {n : ℕ} (w : Fin n→ℂ) (β : ℝ) (σ : Fin n→Fin 3) (j : Fin n) : ℂ :=
  if σ j=0 then 1 else if σ j=1 then (β/2:ℝ)*w j else (β/2:ℝ)*conj (w j)

def riesz {n : ℕ} (ξ : ℕ→V) (χ : V→X→ℂ) (w : Fin n→ℂ) (β : ℝ) (x : X) : ℂ :=
  ∏ j,(1+(β:ℂ)*(↑((w j*χ (ξ j) x).re):ℂ))

omit [MeasurableSpace X] in
theorem character_total {n : ℕ} (χ : V→X→ℂ) (h₀ : ∀ x,χ 0 x=1)
    (hAdd : ∀ v v' x,χ (v+v') x=χ v x*χ v' x) (v : Fin n→V) (x : X) :
    χ (∑ j,v j) x=∏ j,χ (v j) x := by
  have H (B : Finset (Fin n)) : χ (∑ j∈B,v j) x=∏ j∈B,χ (v j) x := by
    induction B using Finset.induction_on with
    | empty => simp only [Finset.sum_empty,Finset.prod_empty,h₀]
    | @insert j B hj ih =>
      rw [Finset.sum_insert hj,Finset.prod_insert hj,hAdd,ih]
  exact H Finset.univ

omit [MeasurableSpace X] in
theorem riesz_total_expansion {n : ℕ} (ξ : ℕ→V) (χ : V→X→ℂ)
    (h₀ : ∀ x,χ 0 x=1) (hAdd : ∀ v v' x,χ (v+v') x=χ v x*χ v' x)
    (hNeg : ∀ v x,χ (-v) x=conj (χ v x)) (w : Fin n→ℂ) (β : ℝ) (x : X) :
    riesz ξ χ w β x=
      ∑ σ : Fin n→Fin 3,(∏ j,coefficientLetter w β σ j)*χ (signedFrequency ξ σ) x := by
  let F (j : Fin n) (k : Fin 3) :=
    coefficientLetter w β (fun _=>k) j * χ (signedLetter ξ (fun _=>k) j) x
  have hF (j : Fin n) : (∑ k,F j k)=1+(β:ℂ)*(↑((w j*χ (ξ j) x).re):ℂ) := by
    rw [Fin.sum_univ_three]
    simp only [F,coefficientLetter,signedLetter,show (1:Fin 3)≠0 by decide,
      show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,if_false,if_true,hNeg,one_mul,h₀]
    have H : conj (w j)*conj (χ (ξ j) x)=conj (w j*χ (ξ j) x) := (map_mul _ _ _).symm
    simp only [mul_assoc,H]
    have hC : (w j*χ (ξ j) x)+conj (w j*χ (ξ j) x)=
        (2:ℂ)*(↑((w j*χ (ξ j) x).re):ℂ) := by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
    push_cast
    calc
      _ = 1+(β:ℂ)/2*((w j*χ (ξ j) x)+conj (w j*χ (ξ j) x)) := by ring
      _ = _ := by rw [hC]; ring
  unfold riesz
  simp_rw [←hF]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [F]
  change (∏ j,coefficientLetter w β σ j*χ (signedLetter ξ σ j) x)=_
  rw [Finset.prod_mul_distrib,←character_total χ h₀ hAdd]
  rfl

/-- A low-pass probability eliminates every nonconstant Riesz mode.
Its bounded-density use in the geometric cell count is a separate
ingredient; this lemma computes the exact normalization. -/
theorem riesz_integral_one {n : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (ξ : ℕ→V) (hξ : ∀ k,4*‖ξ k‖≤‖ξ (k+1)‖) (hfirst : 4≤‖ξ 0‖)
    (χ : V→X→ℂ) (hχ : ∀ v,Measurable (χ v)) (hUnit : ∀ v x,‖χ v x‖=1)
    (h₀ : ∀ x,χ 0 x=1) (hAdd : ∀ v v' x,χ (v+v') x=χ v x*χ v' x)
    (hNeg : ∀ v x,χ (-v) x=conj (χ v x))
    (hBand : ∀ v, 1≤‖v‖ → (∫ x,χ v x ∂μ)=0) (w : Fin n→ℂ) (β : ℝ) :
    (∫ x,riesz ξ χ w β x ∂μ)=1 := by
  let c (σ : Fin n→Fin 3) := ∏ j,coefficientLetter w β σ j
  have hInt (σ : Fin n→Fin 3) : Integrable (χ (signedFrequency ξ σ)) μ :=
    ⟨(hχ _).aestronglyMeasurable,HasFiniteIntegral.of_bounded (ae_of_all _ (fun x=>(hUnit _ x).le))⟩
  simp_rw [riesz_total_expansion ξ χ h₀ hAdd hNeg w β]
  rw [integral_finset_sum _ (fun σ _=>(hInt σ).const_mul (c σ))]
  change (∑ σ : Fin n→Fin 3,∫ x,c σ*χ (signedFrequency ξ σ) x ∂μ)=1
  have e (σ : Fin n→Fin 3) : (∫ x,c σ*χ (signedFrequency ξ σ) x ∂μ)=
      c σ*(∫ x,χ (signedFrequency ξ σ) x ∂μ) := integral_const_mul (c σ) (χ (signedFrequency ξ σ))
  simp_rw [e]
  rw [Finset.sum_eq_single_of_mem (fun _=>0) (Finset.mem_univ _) (fun σ _ hσ=>?_)]
  · have hg : signedFrequency ξ (fun _=>0 : Fin n→Fin 3)=0 := by
      simp only [signedFrequency,signedLetter,if_true,Finset.sum_const_zero]
    rw [hg]
    simp only [c,coefficientLetter,if_true,Finset.prod_const_one,h₀,integral_const,probReal_univ,
      one_smul,one_mul]
  · simp only [hBand _ (signedFrequency_norm ξ hξ hfirst σ hσ),mul_zero]


#print axioms signedFrequency_norm
#print axioms riesz_total_expansion
#print axioms riesz_integral_one
end PeakFlat.RieszOrthogonality
