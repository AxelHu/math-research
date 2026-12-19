import MultiplicativeConvolutions.ProjectiveChartRank
import MultiplicativeConvolutions.SphericalChartMeasure

/-! The remaining direction assertion of Corollary 1.3: the actual normalized direction from every center, with respect to the genuine spherical surface measure. One may assign the center any value; already the entire pivot hyperplane has zero source mass. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalRadialDirection
open Set MeasureTheory Metric
open MultiplicativeConvolutions.ProjectiveCharts MultiplicativeConvolutions.ProjectiveChartRank
open MultiplicativeConvolutions.SphericalChartMeasure MultiplicativeConvolutions.SphericalNullCone
open MultiplicativeConvolutions.BareAffineSystem MultiplicativeConvolutions.BareNonAtoms
open MultiplicativeConvolutions.CoordinateBallEnergy MultiplicativeConvolutions.IntegerGridMarginal
open scoped Classical ENNReal
variable {q : ℕ}
def direction (c x : X q) : Sphere q:=
  if h : eucl (x-c)=0 then ray 1 one_ne_zero 0 else unit (eucl (x-c)) h
theorem direction_formula (c x : X q) (hn : eucl (x-c)≠0) :
    (direction c x).val=‖eucl (x-c)‖⁻¹ • eucl (x-c):=by rw [direction,dif_neg hn,unit_val]
theorem measurable_direction (c : X q) : Measurable (direction c):=by
  let z (x : X q):=eucl (x-c)
  have hz : Measurable z:=(PiLp.continuous_toLp 2 _).measurable.comp (measurable_id.sub measurable_const)
  have hval : (fun x=>(direction c x).val)=(fun x=>if z x=0 then (ray 1 one_ne_zero (0:Y q)).val else ‖z x‖⁻¹ • z x):=by
    funext x;by_cases hh:z x=0 <;>simp only [direction,z] at * <;>simp [hh,unit_val]
  have hmeas : Measurable (fun x=>(direction c x).val):=by
    rw [hval];exact Measurable.ite (measurableSet_eq_fun hz measurable_const) measurable_const (hz.norm.inv.smul hz)
  exact hmeas.subtype_mk
theorem direction_is_chart (c : X q) (σ : ℝ) (hσ : σ≠0) {x : X q} (hx : x∈half c σ) :
    direction c x=ray σ hσ (chart c x):=by
  let r:=(x 0-c 0)/σ
  have hpos : 0<r:=by
    change 0<σ*(x 0-c 0) at hx
    exact div_pos_iff.mpr (by rcases mul_pos_iff.mp hx with h|h;exact Or.inl ⟨h.2,h.1⟩;exact Or.inr ⟨h.2,h.1⟩)
  have hden : x 0-c 0≠0:=right_ne_zero_of_mul (ne_of_gt hx)
  have he : x-c=r • seed σ (chart c x):=by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · change x 0-c 0=(x 0-c 0)/σ*σ
      rw [div_mul_cancel₀ _ hσ]
    · change x j.succ-c j.succ=(x 0-c 0)/σ*(σ*((x j.succ-c j.succ)/(x 0-c 0)))
      field_simp
  have he' : eucl (x-c)=r • eucl (seed σ (chart c x)):=congrArg eucl he
  have hn: eucl (x-c)≠0:=he'.symm ▸ smul_ne_zero hpos.ne' (seed_ne σ hσ _)
  rw [direction,dif_neg hn]
  exact (show unit (eucl (x-c)) hn=unit _ (seed_ne σ hσ _) from by
    simp only [he'];apply unit_smul _ hpos)
theorem measurable_chart (c : X q) : Measurable (chart c):=by
  apply measurable_pi_lambda
  intro j
  exact ((measurable_pi_apply _).sub measurable_const).div ((measurable_pi_apply _).sub measurable_const)
variable {m : Fin (q+1)→ℕ} [∀ i,NeZero (m i)] (b s : ∀ i,Fin (m i)→ℝ)
    (hs : ∀ i j,0 < |s i j| ∧ |s i j|<1) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
theorem slope_all (hp : ∀ i j,0<μ i {j}) (hn : ∀ i,(laws b s hs μ i).support.Nontrivial)
    (hDim : (q:ℝ)<∑ i,lowerDimension (laws b s hs μ i)) (c : X q) (σ : ℝ) (hσ : σ≠0) :
    ((Measure.pi (laws b s hs μ)).restrict (half c σ)).map (fun x=>eucl (chart c x))≪volume:=by
  cases q with
  | zero=>
    apply Measure.AbsolutelyContinuous.mk
    intro S _ hm
    have he : S=∅:=by
      by_contra h
      obtain ⟨u,hu⟩:=Set.nonempty_iff_ne_empty.mpr h
      have ha : S=univ:=Set.eq_univ_of_forall (fun y=>Subsingleton.elim u y ▸ hu)
      rw [ha] at hm
      exact (Measure.measure_univ_ne_zero.mpr (NeZero.ne _)) hm
    simp [he]
  | succ n=>exact slope_image b s hs μ hp hn hDim c σ hσ
theorem every_center_surface (hp : ∀ i j,0<μ i {j}) (hn : ∀ i,(laws b s hs μ i).support.Nontrivial)
    (hDim : (q:ℝ)<∑ i,lowerDimension (laws b s hs μ i)) (c : X q) :
    (Measure.pi (laws b s hs μ)).map (direction c)≪(volume : Measure (Space q)).toSphere:=by
  letI (i : Fin (q+1)) : IsProbabilityMeasure (laws b s hs μ i):=inferInstanceAs (IsProbabilityMeasure (MultiplicativeConvolutions.GlobalAnalyticSublevel.rawLaw (invariantCode (b i) (s i) (hs i)) (μ i)))
  let P:=Measure.pi (laws b s hs μ)
  apply Measure.AbsolutelyContinuous.mk
  intro S hS hzero
  have hhalf (σ : ℝ) (hσ : σ≠0) : P ((direction c ⁻¹' S)∩half c σ)=0:=by
    let A:=ray σ hσ ⁻¹' S
    let L:=P.restrict (half c σ)
    have hnull : (volume : Measure (EuclideanSpace ℝ (Fin q))) (WithLp.ofLp ⁻¹' A)=0:=
      (PiLp.volume_preserving_ofLp (Fin q)).preimage_null (slope_surface_null σ hσ S hzero)
    have hc : L (chart c ⁻¹' A)=0:=
      Measure.preimage_null_of_map_null ((PiLp.continuous_toLp 2 _).measurable.comp (measurable_chart c)).aemeasurable
        ((slope_all b s hs μ hp hn hDim c σ hσ) hnull)
    rw [show L (chart c ⁻¹' A)=P ((chart c ⁻¹' A)∩half c σ) from Measure.restrict_apply' (half_open c σ).measurableSet] at hc
    apply measure_mono_null _ hc
    intro x hx
    exact ⟨show ray σ hσ (chart c x)∈S from (direction_is_chart c σ hσ hx.2) ▸ hx.1,hx.2⟩
  have hpoint : P {x | x 0=c 0}=0:=(measurePreserving_eval (laws b s hs μ) 0).preimage_null
    (nonatomic _ _ (hs 0) (μ 0) (hp 0) (hn 0) (c 0))
  rw [Measure.map_apply (measurable_direction c) hS]
  apply measure_mono_null _ (measure_union_null (measure_union_null (hhalf 1 one_ne_zero) (hhalf (-1) (by norm_num))) hpoint)
  intro x hx
  rcases lt_trichotomy (x 0) (c 0) with h|h|h
  · exact Or.inl (Or.inr ⟨hx,show 0<(-1:ℝ)*(x 0-c 0) by linarith⟩)
  · exact Or.inr h
  · exact Or.inl (Or.inl ⟨hx,show 0<(1:ℝ)*(x 0-c 0) by linarith⟩)
end MultiplicativeConvolutions.OriginalRadialDirection
