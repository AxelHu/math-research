import ConditionalPowers.ProjectedSetTransfer

/-! A source for each approximating dimension. The data in this
module never require the projection or slicing conclusion for the
nonlinear law as a hypothesis. -/

noncomputable section
set_option maxHeartbeats 1800000
namespace ConditionalPowers.ProjectedSetInputs
open MeasureTheory Set Metric Real Filter Topology
open scoped ENNReal
open TransferStops BernoulliPrepend RealStopGeometry FibreMeasure
  ProjectionExceptionalSet SchubertReadout ProjectedSetTransfer

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
  [HasBesicovitchCovering Z] [StandardBorelSpace Z]

/-- One finite product model with its source hypotheses. The last
field asks only for a Borel subset of S of positive image mass. The
coordinate types, alphabets and tests may vary with the model. -/
structure Model (k q : ℕ) (S : Set Z) (t : ℝ) where
  I : Type*
  [finI : Fintype I]
  [decI : DecidableEq I]
  Letters : I → Type*
  [finL : ∀ i, Fintype (Letters i)]
  [measL : ∀ i, MeasurableSpace (Letters i)]
  [singleL : ∀ i, MeasurableSingletonClass (Letters i)]
  [topL : ∀ i, TopologicalSpace (Letters i)]
  [discL : ∀ i, DiscreteTopology (Letters i)]
  [borelL : ∀ i, BorelSpace (Letters i)]
  [nonemptyL : ∀ i, Nonempty (Letters i)]
  T : I → Type*
  [groupT : ∀ i, NormedAddCommGroup (T i)]
  [normT : ∀ i, NormedSpace ℝ (T i)]
  [finT : ∀ i, FiniteDimensional ℝ (T i)]
  [measT : ∀ i, MeasurableSpace (T i)]
  [borelT : ∀ i, BorelSpace (T i)]
  [countableT : ∀ i, SecondCountableTopology (T i)]
  [standardT : StandardBorelSpace (∀ i, T i)]
  [coveringT : HasBesicovitchCovering (∀ i, T i)]
  F : Type*
  [groupF : NormedAddCommGroup F]
  [innerF : InnerProductSpace ℝ F]
  [finF : FiniteDimensional ℝ F]
  [measF : MeasurableSpace F]
  [borelF : BorelSpace F]
  ι : Type*
  [countableTests : Countable ι]
  p : ∀ i, Measure (Letters i)
  [prob : ∀ i, IsProbabilityMeasure (p i)]
  hp : ∀ i a, 0 < p i {a}
  L : ∀ i, Letters i → T i →L[ℝ] T i
  b : ∀ i, Letters i → T i
  code : ∀ i, (ℕ → Letters i) → T i
  hE : ∀ i, Measurable (code i)
  recurrence : ∀ i x, code i x = b i (x 0) + L i (x 0) (code i (fun j => x (j+1)))
  d : ∀ i, Letters i → ℝ
  hd : ∀ i a, 0 < d i a
  hL : ∀ i a x, ‖L i a x‖ = exp (-d i a)*‖x‖
  coded : Continuous (RealStopGeometry.eval code)
  e : (∀ i, T i) ≃L[ℝ] F
  G : (∀ i, T i) → Z
  mG : Measurable G
  U : Set (∀ i, T i)
  oU : IsOpen U
  analytic : AnalyticOnNhd ℝ G U
  upper : ∀ y ∈ U, Module.finrank ℝ (fderiv ℝ G y).range ≤ q+k
  attained : ∃ x ∈ U, Module.finrank ℝ (fderiv ℝ G x).range = q+k
  V : ι → Submodule ℝ (∀ i, T i)
  whole : ι
  all : V whole = ⊤
  h : ι → ℝ
  hw : h whole = 0
  pos : ∀ i, i ≠ whole → 0 < h i
  source : ∀ i, ∃ x ∈ U, t ≤ OriginalAnalyticRankTests.rankOn G (V i) x + h i
  dim : ((∀ i, T i) →L[ℝ] (Fin k → ℝ)) → ℝ
  joint : ((∀ i, T i) →L[ℝ] (Option (Fin k) → ℝ)) → ℝ
  hl : LowerSemicontinuous dim
  hex : ∀ P : (∀ i, T i) →L[ℝ] (Fin k → ℝ),
    exactLocal (((addressLaw p).map (eval code)).map P) (dim P)
  hlJ : LowerSemicontinuous joint
  hexJ : ∀ P : (∀ i, T i) →L[ℝ] (Option (Fin k) → ℝ),
    exactLocal (((addressLaw p).map (eval code)).map P) (joint P)
  low : ∀ M i, dim M ≤ OriginalChartStrictness.rk M (V i) + h i
  minD : ∀ M, ∃ i, dim M = OriginalChartStrictness.rk M (V i) + h i
  minJ : ∀ M, ∃ i, joint M = OriginalChartStrictness.rk M (V i) + h i
  s : ℝ
  sourceED : exactLocal ((addressLaw p).map (eval code)) s
  imageED : exactLocal ((((addressLaw p).map (eval code)).restrict U).map G) t
  inside : ∃ A : Set Z, A ⊆ S ∧ MeasurableSet A ∧
    0 < (((addressLaw p).map (eval code)).restrict U).map G A

variable {k m q : ℕ} {S : Set Z} {t : ℝ}

/-- Scalar analytic nullity on the open set, stated for the actual
evaluated address measure. -/
def Model.zeroSet (a : Model k q S t) : Prop :=
  letI := a.finI
  letI := a.groupT
  letI := a.normT
  letI := a.measT
  letI := a.measL
  letI := a.prob
  ∀ f : (∀ i, a.T i) → ℝ, AnalyticOnNhd ℝ f a.U → (∃ z ∈ a.U, f z ≠ 0) →
    ∀ᵐ x ∂((addressLaw a.p).map (eval a.code)).restrict a.U, f x ≠ 0

universe uI uA uT uF uV

structure Input (k q : ℕ) (S : Set Z) (t : ℝ) where
  model : Model.{_,uI,uA,uT,uF,uV} k q S t
  nullity : model.zeroSet

/-- The common chart Frostman input of the nonlinear measure theorem. -/
def ChartFrostman (m k q : ℕ) : Prop :=
  ∀ K : Set (TubeGridLabels.E (k*(m-k))), MeasurableSet K →
    ((k*(m-k)-q : ℕ) : ℝ≥0∞) < dimH K →
    ∃ ν : Measure (TubeGridLabels.E (k*(m-k))), IsProbabilityMeasure ν ∧
      (∀ᵐ a ∂ν, a ∈ K) ∧ ∃ c γ : ℝ, 0 < γ ∧ ∀ a r, 0 < r → r ≤ 1 →
        ν.real (ball a r) ≤ c*r^(((k*(m-k)-q : ℕ) : ℝ)+γ)

/-- Apply the orthogonal measure theorem to the actual image law of
one model. Retain the full incidence varieties from every chart. -/
theorem witness (hk : 0 < k) (hkt : (k : ℝ) < t) (basis : Module.Basis (Fin m) ℝ Z)
    (frostman : ChartFrostman m k q) (data : Input k q S t) : Witness m k q S t := by
  classical
  obtain ⟨model,nullity⟩ := data
  obtain ⟨I,Letters,T,F,ι,p,hp,L,b,code,hE,rec,d,hd,hL,coded,e,G,mG,U,oU,analytic,upper,attained,
    V,whole,all,h,hw,pos,source,dim,joint,hl,hex,hlJ,hexJ,low,minD,minJ,s,
    sourceED,imageED,A,hsub,hA,hpos⟩ := model
  have ht := image_bound upper hw source
  have hq : 1 ≤ q := by
    have bound : k < q+k := Nat.cast_lt.mp (hkt.trans_le ht)
    omega
  obtain ⟨_,W,L',R,_,hb,hm,hr,_,_,law⟩ :=
    ProjectionLawFromInputs.measure hk hq p hp L b code hE rec d hd hL coded e basis G mG U oU
      analytic upper attained V whole all h hw pos t source dim joint hl hex hlJ hexJ low minD minJ
      s frostman nullity sourceED imageED
  have hc : k < ⌈t⌉₊ := Nat.lt_ceil.mpr hkt
  let ρ := (((addressLaw p).map (eval code)).restrict U).map G
  refine ⟨ht,ρ,inferInstance,A,hsub,hA,hpos,?_⟩
  have heq : k*(m-k)-(⌈t⌉₊-k) = k*(m-k)+k-⌈t⌉₊ := by omega
  rw [heq] at hb
  apply OriginalCountablePlanes.pack W L' R _ _ _ hb hm hr
  intro K hK ho
  exact OriginalPlaneSetPassage.good_of_law _ _ _ _ _ _ _ K (law K hK ho)

/-- Set projections from the original approximating source data.
No choice of a common rank-test family or a uniform ambient product
for the approximating laws is required. -/
theorem projections (hk : 0 < k) (hkt : (k : ℝ) < t) (hs : dimH S = ENNReal.ofReal t)
    (basis : Module.Basis (Fin m) ℝ Z) (frostman : ChartFrostman m k q)
    {u : ℕ → ℝ} (lim : Tendsto u atTop (𝓝 t))
    (models : ∀ n, (k : ℝ) < u n → Nonempty (Input k q S (u n))) :
    t ≤ ((q+k : ℕ) : ℝ) ∧
    Covered k (k*(m-k)+k-⌈t⌉₊) (k*(m-k)-q) (projectsAndSlices k S) ∧
    dimH (exceptional k (projectsAndSlices k S)) ≤
      ((k*(m-k)+k-⌈t⌉₊ : ℕ) : ℝ≥0∞) := by
  apply of_sequence hkt hs lim
  intro n hn
  obtain ⟨data⟩ := models n hn
  exact witness hk hn basis frostman data

end ConditionalPowers.ProjectedSetInputs
