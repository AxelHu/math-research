import MultiplicativeConvolutions.StationaryGoodPath
import MultiplicativeConvolutions.StationaryPathEntropyBound
import MultiplicativeConvolutions.DisplacementLabelCounting
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! A stationary near-displacement at scale N forces the conditional
grid entropy to be at least (1 - N δ)(log N - O(1)). -/
noncomputable section
namespace MultiplicativeConvolutions.DisplacementForcesEntropy
open MeasureTheory Filter Set
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ActualObservationChain
open MultiplicativeConvolutions.StationaryGoodPath
open MultiplicativeConvolutions.StationaryPathEntropyBound
open MultiplicativeConvolutions.DisplacementLabelCounting
open scoped Classical BigOperators ENNReal

variable {J : Type*} [Fintype J]

def badDisplacement (z : J→ℝ) (δ : ℝ) : Set ((J→ℝ)×(J→ℝ)) :=
  ⋃ j,{x | δ < |x.2 j-x.1 j-z j|}

theorem measurable_badDisplacement (z : J→ℝ) (δ : ℝ) : MeasurableSet (badDisplacement z δ) := by
  unfold badDisplacement
  apply MeasurableSet.iUnion
  intro j
  apply measurableSet_lt measurable_const
  have h₁ : Measurable (fun x : (J→ℝ)×(J→ℝ)=>x.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  have h₂ : Measurable (fun x : (J→ℝ)×(J→ℝ)=>x.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  have h : Measurable (fun x : (J→ℝ)×(J→ℝ)=>x.2 j-x.1 j-z j) :=
    (h₂.sub h₁).sub_const (z j)
  exact continuous_abs.measurable.comp h

set_option maxHeartbeats 1500000 in
theorem displacement_forces_entropy
    (μ : Measure (J→ℝ)) [IsProbabilityMeasure μ] (π : Measure ((J→ℝ)×(J→ℝ))) [IsProbabilityMeasure π]
    (hF : π.map Prod.fst=μ) (hS : π.map Prod.snd=μ)
    (N M K r s f T : ℕ) (hN : 0<N) (z : J→ℝ) (δ L : ℝ) (hδ : δ≤(N:ℝ)⁻¹) (hL : 0≤L)
    (hBad : π.real (badDisplacement z δ)≤δ)
    (hZ : ∀ j,|z j|≤(M:ℝ)) (j : J) (hz : 0 < |z j|) (hT : (3:ℝ)≤(T:ℝ)*|z j|)
    (P : (J→ℝ)→(J→ℝ)) (hPm : Measurable P)
    (hP : ∀ y c : J→ℝ,∀ a : ℝ,(∀ j,|y j-(c j+a*z j)|≤1)→
      ∀ j,|P y j-P c j|≤(K:ℝ))
    (hSupp : μ {x | ¬∀ j,-(f:ℝ)≤x j ∧ x j≤f}=0)
    (hLM : L≤Real.log N-Real.log (2*T+1)-Real.log
      ((2*(M+2)+1)^(Fintype.card J)*(2*(K+1)+1)^(Fintype.card J):ℕ)) :
    (1-(N:ℝ)*δ)*L ≤
      conditionalEntropy (joint μ (fun x=>(floorWord r (fun j=>x j/(N:ℝ)),floorWord s (P x)))
        (floorWord f)) := by
  let B := badDisplacement z δ
  let S : Set (J→ℝ) := {x | ∀ j,-(f:ℝ)≤x j ∧ x j≤f}
  have hS' : MeasurableSet S := by
    have he : S=(⋂ j,{x : J→ℝ | -(f:ℝ)≤x j ∧ x j≤f}) := by ext x; simp [S]
    rw [he]
    exact MeasurableSet.iInter fun j=>(measurableSet_le measurable_const (measurable_pi_apply j)).inter
      (measurableSet_le (measurable_pi_apply j) measurable_const)
  obtain ⟨ν,hν,hMain,U,hU,hMass,hPath⟩ :=
    stationary_good_path μ π hF hS B (measurable_badDisplacement z δ) δ hBad S hS' hSupp N
  letI := hν
  let cw (x : J→ℝ) := (floorWord r (fun j=>x j/(N:ℝ)),floorWord s (P x))
  let fw (x : J→ℝ) := floorWord f x
  let v (x : ℕ→J→ℝ) (i : Fin N) := (cw (x i),fw (x i))
  have hCw : Measurable cw :=
    ((measurable_floorWord r).comp (measurable_pi_lambda _ fun j=>(measurable_pi_apply j).div_const _)).prodMk
      ((measurable_floorWord s).comp hPm)
  have hFw : Measurable fw := measurable_floorWord f
  have hVm : Measurable v :=
    measurable_pi_lambda _ fun i=>(hCw.prodMk hFw).comp (measurable_pi_apply i.val)
  have hMarg (i : Fin N) : ν.map (fun x=>v x i)=μ.map (fun x=>(cw x,fw x)) := by
    rw [show (fun x=>v x i)=(fun x=>(cw x,fw x)) ∘ (fun x=>x i.val) by rfl,
      ←Measure.map_map (hCw.prodMk hFw) (measurable_pi_apply i.val),hMain i.val]
  let D := (2*(M+2)+1)^(Fintype.card J)*(2*(K+1)+1)^(Fintype.card J)
  have hD : 0<D := by unfold D; positivity
  have hCL (x : ℕ→J→ℝ) (hx : x∈U) : (profileCoarse (v x)).card≤D ∧
      ∀ b, profileFineCount (v x) b≤2*T+1 := by
    have hStep (i : ℕ) (hi : i<N) (k : J) : |x (i+1) k-x i k-z k|≤(N:ℝ)⁻¹ := by
      apply (le_of_not_gt ?_).trans hδ
      intro hh
      exact (hPath x hx).1 i hi (mem_iUnion.mpr ⟨k,hh⟩)
    constructor
    · have hE : profileCoarse (v x)=Finset.univ.image (fun i : Fin N=>
          (floorWord r (fun j=>x i j/(N:ℝ)),floorWord s (P (x i)))) := by
        ext u
        simp only [profileCoarse,v,cw,Finset.mem_image]
      rw [hE]
      exact near_path_coarse_transverse_card N M K r s x z P hN hStep hZ hP
    · intro b
      have hE : profileFineCount (v x) b=
          (Finset.univ.filter (fun i : Fin N=>floorWord f (x i)=b)).card := by
        unfold profileFineCount
        congr 1
        ext i
        simp only [v,fw,Finset.mem_filter]
      rw [hE]
      exact near_path_fine_count N f T x z hN hStep (fun i _=> (hPath x hx).2 i) j hz hT b

  have hEnt := stationary_path_label_entropy_lower hN ν v hVm μ cw fw hCw hFw hMarg U
    D (2*T+1) hD (by omega) L hL
    (by simpa only [D,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using hLM) hCL
  exact (mul_le_mul_of_nonneg_right hMass hL).trans hEnt

end MultiplicativeConvolutions.DisplacementForcesEntropy
