import PeakFlat.StoppedArrayTransport
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-! First-stopped arrays of scaled isometries stay in the same class
after removing the common stopping scale. -/
noncomputable section
namespace PeakFlat.ScaledSimilarityClosure
open ActualStoppedLaw FirstStoppedMixture StoppedArrayTransport
open scoped ENNReal

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def adjointRatio (A : V→L[ℝ] V) (r : ℝ) : Prop :=
  ∀ v,‖A.adjoint v‖=r*‖v‖

theorem adjointRatio_comp {A B : V→L[ℝ] V} {a b : ℝ}
    (hA : adjointRatio A a) (hB : adjointRatio B b) : adjointRatio (A.comp B) (b*a) := by
  intro v
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply,hB,hA,mul_assoc]

theorem adjointRatio_smul {A : V→L[ℝ] V} {a s : ℝ} (hs : 0≤s) (hA : adjointRatio A a) :
    adjointRatio (s • A) (s*a) := by
  intro v
  rw [map_smul,ContinuousLinearMap.smul_apply,norm_smul,Real.norm_of_nonneg hs,hA,mul_assoc]

theorem adjointRatio_scaled_isometry (C : V ≃ₗᵢ[ℝ] V) {r : ℝ} (hr : 0≤r) :
    adjointRatio (r • C.toContinuousLinearEquiv.toContinuousLinearMap) r := by
  have H : adjointRatio C.toContinuousLinearEquiv.toContinuousLinearMap 1 := by
    intro v
    rw [C.adjoint_eq_symm,one_mul]
    exact C.symm.norm_map v
  simpa only [mul_one] using adjointRatio_smul hr H

def factorsAt (Q : V→L[ℝ] W) (s : AffineState V W) : Prop :=
  ∃ C : V→L[ℝ] V,s.linear=Q.comp C ∧ adjointRatio C s.scale

theorem factorsAt_next (Q : V→L[ℝ] W) {s : AffineState V W} (hs : factorsAt Q s)
    {A : V→L[ℝ] V} {r : ℝ} (hA : adjointRatio A r) (w : V) :
    factorsAt Q (next s A w r) := by
  obtain ⟨C,hC,hRatio⟩ := hs
  refine ⟨C.comp A,?_ ,adjointRatio_comp hRatio hA⟩
  change s.linear.comp A=Q.comp (C.comp A)
  rw [hC,ContinuousLinearMap.comp_assoc]

theorem factorsAt_stoppedLeaves {M : ℕ} (p : Fin M→ℝ≥0∞)
    (A : Fin M→V→L[ℝ] V) (w : Fin M→V) (r : Fin M→ℝ) (hA : ∀ i,adjointRatio (A i) (r i))
    (Q : V→L[ℝ] W) (stop : AffineState V W→Bool) (N : ℕ) (s : AffineState V W)
    (hs : factorsAt Q s) :
    ∀ q∈stoppedLeaves stop (branch p A w r) N s,factorsAt Q q.2 := by
  induction N generalizing s with
  | zero =>
    intro q hq
    simp [stoppedLeaves] at hq
    subst q
    exact hs
  | succ N ih =>
    intro u hu
    cases hS : stop s with
    | true =>
      simp [stoppedLeaves,hS] at hu
      subst u
      exact hs
    | false =>
      simp only [stoppedLeaves,hS,Bool.false_eq_true,if_false,List.mem_flatMap,List.mem_map] at hu
      obtain ⟨q,hq,z,hz,rfl⟩ := hu
      obtain ⟨i,rfl⟩ : ∃ i : Fin M,(p i,next s (A i) (w i) (r i))=q :=
        List.mem_ofFn.mp hq
      exact ih _ (factorsAt_next Q hs (hA i) (w i)) z hz

theorem stopped_normalized_factor {M : ℕ}
    (p : Fin M→ℝ≥0∞) (A : Fin M→V→L[ℝ] V) (w : Fin M→V) (r : Fin M→ℝ)
    (hA : ∀ i,adjointRatio (A i) (r i)) (Q : V→L[ℝ] W)
    {a β ρ : ℝ} (ha : 0<a) (hβ : 0≤β) (hLo : ∀ i,a≤r i) (hHi : ∀ i,r i≤β)
    (N : ℕ) (s : AffineState V W) (hρ : 0<ρ) (hs : factorsAt Q s)
    (hScale : a*ρ≤s.scale) (hDepth : β^N*s.scale≤ρ)
    (q : ℝ≥0∞×AffineState V W)
    (hq : q∈stoppedLeaves (fun z=>decide (z.scale≤ρ)) (branch p A w r) N s) :
    ∃ C : V→L[ℝ] V,∃ τ∈Set.Icc a 1,ρ⁻¹ • q.2.linear=Q.comp C ∧ adjointRatio C τ := by
  obtain ⟨u,hu,hU⟩ := factorsAt_stoppedLeaves p A w r hA Q _ N s hs q hq
  have H := actual_stopped_scales p A w r ha hβ hLo hHi s N hρ hScale hDepth q hq
  refine ⟨ρ⁻¹ • u,ρ⁻¹*q.2.scale,⟨?_ ,?_⟩,?_ ,adjointRatio_smul (inv_nonneg.mpr hρ.le) hU⟩
  · rw [←div_eq_inv_mul,le_div_iff₀ hρ]
    exact H.1
  · rw [←div_eq_inv_mul,div_le_one₀ hρ]
    exact H.2
  rw [hu]
  ext x
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,map_smul]

theorem prefixRows_child_stays_in_ratio_interval {M : ℕ} {I : Type*}
    (p : Fin M→ℝ≥0∞) (A : Fin M→V→L[ℝ] V) (w : Fin M→V) (r : Fin M→ℝ)
    (hA : ∀ i,adjointRatio (A i) (r i)) (Q L : I→V→L[ℝ] W) (initial : I→ℝ)
    {a β ρ : ℝ} (ha : 0<a) (hβ : 0≤β) (hLo : ∀ i,a≤r i) (hHi : ∀ i,r i≤β)
    (N : ℕ) (hρ : 0<ρ)
    (hs : ∀ i,∃ C : V→L[ℝ] V,L i=(Q i).comp C ∧ adjointRatio C (initial i))
    (hScale : ∀ i,a*ρ ≤ initial i) (hDepth : ∀ i,β^N*initial i≤ρ)
    (i : I) (j : Fin (prefixRows p A w r L initial N ρ i).length) :
    ∃ C : V→L[ℝ] V,∃ τ∈Set.Icc a 1,
      ρ⁻¹ • ((prefixRows p A w r L initial N ρ i).get j).2.linear=(Q i).comp C ∧
        adjointRatio C τ :=
  stopped_normalized_factor p A w r hA (Q i) ha hβ hLo hHi N ⟨L i,0,initial i⟩
    hρ (hs i) (hScale i) (hDepth i) _ (List.get_mem (prefixRows p A w r L initial N ρ i) j)

theorem factored_adjoint_norm [CompleteSpace W]
    (Q : V→L[ℝ] W) {C : V→L[ℝ] V} {τ : ℝ} (hτ : adjointRatio C τ) (x : W) :
    ‖(Q.comp C).adjoint x‖=τ*‖Q.adjoint x‖ := by
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply,hτ]

#print axioms stopped_normalized_factor
end PeakFlat.ScaledSimilarityClosure
