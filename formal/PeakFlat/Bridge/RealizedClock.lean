import PeakFlat.Bridge.SimilarityGroup
import PeakFlat.Bridge.ProjectedClock
import PeakFlat.DiscreteRotationGeneration

/-! Once the similarity group of the projected alphabet is relatively
separated, its log character and finite kernel supply the actual clock.
Both the kernel and the clock are existential conclusions. -/

noncomputable section
namespace PeakBridge
open MeasureTheory PeakFlat.ActualMeshRate PeakFlat.PeakProjectionSystem
open PeakFlat.ProjectedDiscreteTraceClock PeakFlat.DiscreteClockWords
  PeakFlat.DiscreteLogarithmicClock PeakFlat.DiscreteRotationGeneration
  PeakFlat.ScaledSimilarityClosure
open scoped ENNReal NNReal

attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule

universe v
variable {V G : Type v} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {J : ℕ}

def HasClock (ν : Measure V) (A : Fin J → V →L[ℝ] V) (b : Fin J → V) (p : Fin J → ℝ) : Prop :=
  ∃ (κ : Type v) (fin : Fintype κ), letI := fin
    ∃ (_ : κ) (d : Fin J → ℕ) (R : Fin J → Equiv.Perm κ) (r : ℝ),
      (∀ i, 0 < d i) ∧ 0 < r ∧ r < 1 ∧ Nonempty (Clock ν A b p d R r)

theorem clock_from_separated_group
    (W : Submodule ℝ V) [MeasurableSpace W] [BorelSpace W] [Nontrivial W]
    (ν : Measure V) [IsProbabilityMeasure ν] (hθ : 0<peakHeight ν)
    (hPeak : peakHeight (ν.map W.orthogonalProjection)=peakHeight ν)
    (A₀ : Fin J → V →L[ℝ] V) (b : Fin J → V)
    (p : Fin J → ℝ) (hp : ∀ i,0<p i) (hm : ∑ i,p i=1)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>A₀ i x+b i))
    (hA₀ : ∀ i x,A₀ i (W.starProjection x)=W.starProjection (A₀ i x))
    (S : ScaledAction G W) (hR : ∀ a, adjointRatio (S.rep a) (S.scale a))
    {B : ℝ} (hB : 0<B) (hsep : ∀ a b, S.Near B a b → a=b)
    (g : Fin J → G) (hgen : Subgroup.closure (Set.range g)=⊤)
    (hRep : ∀ i, S.rep (g i)=restrictLinear W (A₀ i))
    (hratio : ∀ i, S.scale (g i)<1)
    (i₀ : Fin J) (β : ℝ≥0) (hβ : β<1) (hContract : ∀ ξ : V,‖(A₀ i₀).adjoint ξ‖≤(β:ℝ)*‖ξ‖) :
    HasClock ν A₀ b p := by
  haveI := S.discrete_log hB hsep
  have hl (i : Fin J) : 0 < Multiplicative.toAdd (S.logScale (g i)) :=
    neg_pos.mpr (Real.log_neg (S.pos _) (hratio i))
  obtain ⟨r,c,a,d,hr,hr₁,hOne,hMul,ha,hd,hA,hK⟩ :=
    clock_ratios_from_discrete_log S.logScale _ (hl i₀) g hl
  rw [S.recover_scale] at hA
  have hScale (k : G) (hk : c k=0) : S.scale k = 1 :=
    (S.recover_scale k).symm.trans (hK k hk)
  have hf : {k | c k=0}.Finite := by
    apply (S.finite_interval hB hsep one_pos 1).subset
    intro k hk
    exact ⟨(hScale k hk).ge,(hScale k hk).le⟩
  letI : Fintype (K c) := hf.fintype
  have hAR : adjointRatio (S.rep a) r := by rw [← hA]; exact hR _
  have hKR (k : K c) (x : W) : ‖(S.rep k.val).adjoint x‖=‖x‖ := by
    rw [hR,hScale _ k.property,one_mul]
  have hwords (x : G) : ∃ w, wordGroup g w=x :=
    wordGroup_mem_closure g (by rw [hgen]; exact Subgroup.mem_top _)
  exact ⟨K c,inferInstance,⟨1,hOne⟩,d,_,r,fun i => (hd i).1,hr,hr₁,
    projected_clock_from_representation W ν hθ hPeak A₀ b p hp hm hν hA₀ S.rep a hr hr₁ hAR
      c hOne hMul ha hKR g d (fun i => (hd i).2) (fun i => (hd i).1) hwords hRep i₀ β hβ hContract⟩

end PeakBridge
