import MultiplicativeConvolutions.MultiArmIncomingBalance

/-! Haar change of variables for the signed renewal kernel. The transition
has the original consumed word products and the original cut guards. -/
noncomputable section
namespace MultiplicativeConvolutions.SignedHaarStationarity

open MeasureTheory Set
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalWordMass
open MultiplicativeConvolutions.RenewalIncomingBalance
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.MultiArmIncomingBalance
open scoped Classical ENNReal BigOperators

variable {I : Type*} [Fintype I] {n : I→ℕ} {N : ℕ}

def incrementOnArm (s : ∀ i,Fin (n i)→ℝ) (i : I) (a : Fin (n i)) : clockGroup s :=
  ⟨increment s ⟨i,a⟩,increment_mem_clockGroup s ⟨i,a⟩⟩

def wordShift (s : ∀ i,Fin (n i)→ℝ) (t : ℝ) (w : Words n N) : clockGroup s :=
  (∑ i, ((w i).val.map (incrementOnArm s i)).sum) - ⟨diagonal t,diagonal_mem_clockGroup s t⟩

def delayHom (s : ∀ i,Fin (n i)→ℝ) (i : I) : clockGroup s →+ ℝ where
  toFun := delay s i
  map_zero' := rfl
  map_add' := fun _ _ => rfl

theorem wordShift_delay (s : ∀ i,Fin (n i)→ℝ) (t : ℝ) (w : Words n N) (i : I) :
    delay s i (wordShift s t w)=duration (clockDuration (s i)) (w i).val-t := by
  change delayHom s i (wordShift s t w)=_
  rw [wordShift,map_sub,map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [map_list_sum]
    simp [delayHom,delay,incrementOnArm,increment,Pi.single_eq_same,duration,SignedClockGroup.diagonal,List.map_map,Function.comp_def]
  · intro k _ hk
    rw [map_list_sum]
    simp [delayHom,delay,incrementOnArm,increment,Pi.single_eq_of_ne (Ne.symm hk),List.map_map,Function.comp_def]

theorem measurable_incomingArm {J : Type*} [Fintype J] (p d : J→ℝ) (t : ℝ) (w : List J) :
    Measurable fun u => incomingArm p d u t w := by
  unfold incomingArm enters
  apply Measurable.ite
  · have hg : MeasurableSet {u : ℝ | ∀ j,w.reverse.head?=some j→u<d j} := by
      rw [show {u : ℝ | ∀ j,w.reverse.head?=some j→u<d j} =
        ⋂ j, {u : ℝ | w.reverse.head?=some j→u<d j} by ext u; simp]
      apply MeasurableSet.iInter
      intro j
      by_cases hj : w.reverse.head?=some j
      · simpa only [hj,true_implies] using (measurableSet_Iio (a:=d j))
      · simp only [hj,false_implies]; exact MeasurableSet.univ
    exact measurableSet_Ici.inter (hg.inter
      (measurableSet_le measurable_const (measurable_id.add_const t)))
  · exact (measurable_const.mul ((measurable_survive p d).comp
      ((measurable_id.add_const t).sub_const _))).ennreal_ofReal
  · exact measurable_const

theorem measurable_incomingWords (s : ∀ i,Fin (n i)→ℝ) (p : ∀ i,Fin (n i)→ℝ)
    (t : ℝ) (w : Words n N) : Measurable fun v => incomingWords s p t v w :=
  Finset.measurable_prod _ fun i _ => (measurable_incomingArm _ _ _ _).comp
    (continuous_delay s i).measurable

def outgoingWords (s : ∀ i,Fin (n i)→ℝ) (p : ∀ i,Fin (n i)→ℝ)
    (t : ℝ) (v : clockGroup s) (w : Words n N) : ℝ≥0∞ :=
  incomingWords s p t (v+wordShift s t w) w

def transitionIntegral (s : ∀ i,Fin (n i)→ℝ) (p : ∀ i,Fin (n i)→ℝ)
    (N : ℕ) (t : ℝ) (f : clockGroup s→ℝ≥0∞) (v : clockGroup s) : ℝ≥0∞ :=
  ∑ w : Words n N, outgoingWords s p t v w * f (v+wordShift s t w)

theorem haar_stationary_integral (s : ∀ i,Fin (n i)→ℝ) (p : ∀ i,Fin (n i)→ℝ)
    (hp : ∀ i j,0≤p i j) (hp1 : ∀ i,∑ j,p i j=1)
    {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (N : ℕ) (t : ℝ) (ht : 0≤t) (hN : t<(N+1:ℝ)*a)
    (μ : Measure (clockGroup s)) [μ.IsAddHaarMeasure]
    (f : clockGroup s→ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ v,transitionIntegral s p (N+1) t f v ∂μ =
      ∫⁻ v,density s p v * f v ∂μ := by
  let g (w : Words n (N+1)) (v : clockGroup s) := incomingWords s p t v w * f v
  have hg (w : Words n (N+1)) : Measurable (g w) :=
    (measurable_incomingWords s p t w).mul hf
  have hgt (w : Words n (N+1)) : Measurable (fun v => g w (v+wordShift s t w)) :=
    (hg w).comp (measurable_id.add_const _)
  calc
    _ = ∑ w : Words n (N+1),∫⁻ v,g w (v+wordShift s t w) ∂μ :=
      lintegral_finset_sum _ (fun w _ => hgt w)
    _ = ∑ w : Words n (N+1),∫⁻ v,g w v ∂μ := by
      exact Finset.sum_congr rfl (fun w _ => lintegral_add_right_eq_self (g w) (wordShift s t w))
    _ = ∫⁻ v,∑ w : Words n (N+1),g w v ∂μ :=
      (lintegral_finset_sum _ (fun w _ => hg w)).symm
    _ = _ := by
      apply lintegral_congr
      intro v
      simp only [g,←Finset.sum_mul,incomingWords_sum s p hp hp1 ha hA N t ht hN v]

end MultiplicativeConvolutions.SignedHaarStationarity
