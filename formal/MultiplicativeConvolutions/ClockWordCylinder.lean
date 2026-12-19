import MultiplicativeConvolutions.ClockActualWordCut

/-! The true independent Bernoulli prefix cylinders have exactly the
finite transition weights; the good cylinders partition all paths. -/
noncomputable section
namespace MultiplicativeConvolutions.ClockWordCylinder

open MeasureTheory Set
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualRenewalWordMass
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.MultiArmIncomingBalance
open MultiplicativeConvolutions.SignedHaarStationarity
open MultiplicativeConvolutions.ClockOutgoingWeights
open MultiplicativeConvolutions.ClockActualWordCut
open MultiplicativeConvolutions.StoppedCylinders
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.IndependentStoppedTails
open scoped Classical ENNReal BigOperators
variable {I : Type*} [Fintype I] {n : I→ℕ} {K : ℕ}

def prefixCylinder (w : Words n K) : Set (Path n) :=
  Set.univ.pi fun i => cell fun j : Fin (w i).val.length => (w i).val[j.val]

def goodWords (s : ∀ i,Fin (n i)→ℝ) (t : ℝ) (v : clockGroup s) (K : ℕ) : Finset (Words n K) :=
  Finset.univ.filter fun w => ∀ i,cutGuard (clockDuration (s i)) (delay s i v) t (w i).val

theorem measurable_prefixCylinder (w : Words n K) :
    MeasurableSet (prefixCylinder w) :=
  MeasurableSet.univ_pi fun _ => measurable_cell _

omit [Fintype I] in
theorem prefixCylinder_iff (w : Words n K) (x : Path n) :
    x∈prefixCylinder w ↔ ∀ i,prefixList (x i) (w i).val.length=(w i).val := by
  simp only [prefixCylinder,Set.mem_univ_pi,mem_cell_iff]
  apply forall_congr'
  intro i
  constructor
  · intro hx
    calc
      _ = List.ofFn (fun j : Fin (w i).val.length => (w i).val[j.val]) :=
        congrArg List.ofFn (funext hx)
      _ = _ := List.ofFn_getElem
  · intro hx j
    have hh := congrArg (fun l : List (Fin (n i))=>l[j.val]?) hx
    simpa [prefixList,j.isLt] using hh

theorem actualWords_good (s : ∀ i,Fin (n i)→ℝ)
    {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (K : ℕ) (t : ℝ) (v : clockGroup s) (x : Path n)
    (hK : ∀ i,stateCut s ha hA t (embedState v.val) x i≤K) :
    actualWords s ha hA K t v x hK ∈ goodWords s t v K := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i=>?_⟩
  exact (guard_prefix_iff_cut _ ha (hA i) (x i) _ _ _).mpr rfl

omit [Fintype I] in
theorem actualWords_mem_cylinder (s : ∀ i,Fin (n i)→ℝ)
    {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (K : ℕ) (t : ℝ) (v : clockGroup s) (x : Path n)
    (hK : ∀ i,stateCut s ha hA t (embedState v.val) x i≤K) :
    x∈prefixCylinder (actualWords s ha hA K t v x hK) := by
  rw [prefixCylinder_iff]
  intro i
  simp only [actualWords,length_prefixList]

theorem actualWords_eq_of_mem (s : ∀ i,Fin (n i)→ℝ)
    {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (K : ℕ) (t : ℝ) (v : clockGroup s) (w : Words n K) (hw : w∈goodWords s t v K)
    (x : Path n) (hx : x∈prefixCylinder w)
    (hK : ∀ i,stateCut s ha hA t (embedState v.val) x i≤K) :
    actualWords s ha hA K t v x hK=w := by
  funext i
  apply Subtype.ext
  have H := (Finset.mem_filter.mp hw).2 i
  have he := (prefixCylinder_iff w x).mp hx i
  rw [←he] at H
  have hc := (guard_prefix_iff_cut _ ha (hA i) (x i) _ _ _).mp H
  change prefixList (x i) (stateCut s ha hA t (embedState v.val) x i)=(w i).val
  rw [show stateCut s ha hA t (embedState v.val) x i=(w i).val.length from hc,he]

theorem goodWords_partition (s : ∀ i,Fin (n i)→ℝ)
    {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (K : ℕ) (t : ℝ) (v : clockGroup s)
    (hK : ∀ x i,stateCut s ha hA t (embedState v.val) x i≤K) :
    (⋃ w∈goodWords s t v K,prefixCylinder w)=Set.univ ∧
      (goodWords s t v K : Set (Words n K)).PairwiseDisjoint prefixCylinder := by
  constructor
  · refine Set.eq_univ_of_forall fun x => ?_
    exact Set.mem_iUnion₂.mpr ⟨actualWords s ha hA K t v x (hK x),
      actualWords_good s ha hA K t v x (hK x),actualWords_mem_cylinder s ha hA K t v x (hK x)⟩
  · intro w hw z hz hn
    refine Set.disjoint_left.mpr fun x hxw hxz=>hn ?_
    exact (actualWords_eq_of_mem s ha hA K t v w hw x hxw (hK x)).symm.trans
      (actualWords_eq_of_mem s ha hA K t v z hz x hxz (hK x))

theorem wordMass_eq_ofReal {m : ℕ} (p : Fin m→ℝ) (μ : Measure (Fin m))
    (hp : ∀ j,0≤p j) (hμ : ∀ j,μ {j}=ENNReal.ofReal (p j)) (w : List (Fin m)) :
    wordMass μ w=ENNReal.ofReal (wordWeight p w) := by
  induction w with
  | nil => simp [wordMass,wordWeight]
  | cons j w ih =>
    change μ {j}*wordMass μ w=ENNReal.ofReal (p j*wordWeight p w)
    rw [hμ,ih,ENNReal.ofReal_mul (hp j)]

theorem prefixCylinder_mass (p : ∀ i,Fin (n i)→ℝ)
    (μ : ∀ i,Measure (Fin (n i))) [∀ i,IsProbabilityMeasure (μ i)]
    (hp : ∀ i j,0≤p i j) (hμ : ∀ i j,μ i {j}=ENNReal.ofReal (p i j))
    (w : Words n K) :
    Measure.pi (fun i=>law (μ i)) (prefixCylinder w) =
      ∏ i,ENNReal.ofReal (wordWeight (p i) (w i).val) := by
  rw [prefixCylinder,Measure.pi_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [cell,mass_prependWord_image _ _ MeasurableSet.univ,measure_univ,mul_one,
    List.ofFn_getElem,wordMass_eq_ofReal _ _ (hp i) (hμ i)]

end MultiplicativeConvolutions.ClockWordCylinder
