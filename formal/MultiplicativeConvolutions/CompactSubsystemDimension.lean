import MultiplicativeConvolutions.CompactSubsystemCoding
import MultiplicativeConvolutions.PrefixFrostmanMass

/-! Mass of a truly coded uniform law lower-bounds the Hausdorff dimension
of every set of positive measure, for the stopped separated subsystem. -/
noncomputable section
namespace MultiplicativeConvolutions.CompactSubsystemDimension
open MeasureTheory MeasureTheory.Measure Set Topology Metric Filter
open MultiplicativeConvolutions.CompactSubsystemCoding MultiplicativeConvolutions.PrefixFrostmanMass
open scoped ENNReal NNReal MeasureTheory

variable {V : Type*} [MetricSpace V] [MeasurableSpace V] [BorelSpace V] {E : Set V}
  {m : ℕ} [NeZero m]

theorem lower_dimH_of_real_frostman (ν : Measure V) (B : Set V) (hB : 0<ν B)
    (s : ℝ≥0) (_hs : 0<s) {R : ℝ} (hR : 0<R) {C : ℝ≥0∞} (hC : 0<C) (hC₀ : C≠⊤)
    (hAtom : ∀ x,ν {x}=0)
    (hBall : ∀ x r,0<r → r≤R → ν (closedBall x r)≤C*ENNReal.ofReal (r^(s:ℝ))) :
    (s:ℝ≥0∞)≤dimH B := by
  let μ := C⁻¹ • ν
  have hDom : μ≤μH[(s:ℝ)] := by
    refine le_hausdorffMeasure _ μ (ENNReal.ofReal R) (ENNReal.ofReal_pos.mpr hR) (fun T hT=>?_ )
    rw [show μ T=C⁻¹*ν T by simp only [μ,smul_apply,smul_eq_mul]]
    by_cases H : T.Nonempty
    · obtain ⟨x,hx⟩ := H
      by_cases h0 : ediam T=0
      · have hSub : T⊆{x} := by
          intro y hy
          have H := edist_le_ediam_of_mem hy hx
          rw [h0,nonpos_iff_eq_zero,edist_eq_zero] at H
          exact H
        rw [measure_mono_null hSub (hAtom x),mul_zero]
        exact zero_le _
      · have hFin : ediam T≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hT
        let r := (ediam T).toReal
        have hr : 0<r := ENNReal.toReal_pos h0 hFin
        have hrR : r≤R := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hT).trans_eq
          (ENNReal.toReal_ofReal hR.le)
        have hRe : ENNReal.ofReal r=ediam T := ENNReal.ofReal_toReal hFin
        have hSub : T⊆closedBall x r := by
          intro y hy
          have h := edist_le_ediam_of_mem hy hx
          rw [←hRe,edist_dist,ENNReal.ofReal_le_ofReal_iff hr.le] at h
          exact h
        calc
          _ ≤ C⁻¹*(C*ENNReal.ofReal (r^(s:ℝ))) :=
            mul_le_mul_right ((measure_mono hSub).trans (hBall x r hr hrR)) _
          _ = _ := by
            rw [←mul_assoc,ENNReal.inv_mul_cancel hC.ne' hC₀,one_mul]
            have H : (ENNReal.ofReal r)^(s:ℝ)=ENNReal.ofReal (r^(s:ℝ)) :=
              ENNReal.ofReal_rpow_of_nonneg hr.le s.2
            rw [hRe] at H
            exact H.symm
    · rw [Set.not_nonempty_iff_eq_empty.mp H,measure_empty,mul_zero]
      exact zero_le _
  apply le_dimH_of_hausdorffMeasure_ne_zero
  exact ne_of_gt ((ENNReal.mul_pos (ENNReal.inv_pos.mpr hC₀).ne' hB.ne').trans_le
    (by simpa only [μ,smul_apply,smul_eq_mul] using hDom B))

variable [SecondCountableTopology V]

def codedLaw (C : CodingData E m) : Measure V := (productLaw m).map C.code

instance (C : CodingData E m) : IsProbabilityMeasure (codedLaw C) :=
  isProbabilityMeasure_map C.code_measurable.aemeasurable

theorem codedLaw_carries (C : CodingData E m) : codedLaw C E=1 := by
  rw [codedLaw,Measure.map_apply C.code_measurable C.compact.isClosed.measurableSet]
  have h : C.code ⁻¹' E=univ :=
    Set.eq_univ_of_forall (fun w=>C.code_mem w)
  rw [h,measure_univ]

theorem codedLaw_frostman (C : CodingData E m)
    {a g : ℝ} (ha : 0<a) (ha₁ : a<1) (hg : 0<g) (hA : ∀ j,a≤(C.S j).ratio)
    (hSep : ∀ i j,i≠j → ∀ x∈E,∀ y∈E,g≤dist ((C.S i).map x) ((C.S j).map y))
    (s : ℝ≥0) (hs : 0<s) (hPrice : (m:ℝ)⁻¹≤a^(s:ℝ)) :
    ∃ (R : ℝ) (D : ℝ≥0∞),0<R ∧ 0<D ∧ D≠⊤ ∧ (∀ x,codedLaw C {x}=0) ∧
      ∀ x r,0<r → r≤R → codedLaw C (closedBall x r)≤D*ENNReal.ofReal (r^(s:ℝ)) := by
  let R := g/4
  have hR : 0<R := by positivity
  have hM : 0<(m:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne m))
  have hEN : ENNReal.ofReal ((m:ℝ)⁻¹)=(m:ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hM,ENNReal.ofReal_natCast]
  have hB (n : ℕ) (x : V) : codedLaw C (closedBall x (R*a^n))≤(m:ℝ≥0∞)⁻¹^n := by
    apply prefix_mass_closedBall C.code C.code_measurable n x
    intro u v H
    apply C.prefix_agreement_of_small_dist ha ha₁.le hg hA hSep n u v
    have he : 2*(R*a^n)=(g/2)*a^n := by dsimp only [R]; ring
    exact H.trans_eq he
  obtain ⟨D,hD,hBound⟩ := frostman_of_prefix_scales (codedLaw C) hR ha ha₁
    (show 0<(s:ℝ) by exact_mod_cast hs) (inv_nonneg.mpr hM.le) hPrice
    (fun n x=>by rw [ENNReal.ofReal_pow (inv_nonneg.mpr hM.le),hEN]; exact hB n x)
  have hlt : (m:ℝ≥0∞)⁻¹<1 := by
    rw [←hEN]
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)).mpr
      (hPrice.trans_lt (Real.rpow_lt_one ha.le ha₁ (by exact_mod_cast hs)))
  have hAtom (x : V) : codedLaw C {x}=0 := by
    apply nonpos_iff_eq_zero.mp
    refine ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt)
      (Eventually.of_forall fun n=>?_ )
    exact (measure_mono (singleton_subset_iff.mpr (mem_closedBall_self (by positivity)))).trans (hB n x)
  have hC : 0<max D 1 := one_pos.trans_le (le_max_right _ _)
  have hC' : max D 1≠⊤ := (max_lt hD.lt_top (by norm_num)).ne
  exact ⟨R,max D 1,hR,hC,hC',hAtom,fun x r hr hLe=>
    (hBound x r hr hLe).trans (mul_le_mul_left (le_max_left _ _) _)⟩

theorem codedLaw_lower_dimension (C : CodingData E m)
    {a g : ℝ} (ha : 0<a) (ha₁ : a<1) (hg : 0<g) (hA : ∀ j,a≤(C.S j).ratio)
    (hSep : ∀ i j,i≠j → ∀ x∈E,∀ y∈E,g≤dist ((C.S i).map x) ((C.S j).map y))
    (s : ℝ≥0) (hs : 0<s) (hPrice : (m:ℝ)⁻¹≤a^(s:ℝ)) :
    ∀ B : Set V,0<codedLaw C B → (s:ℝ≥0∞)≤dimH B := by
  obtain ⟨R,D,hR,hD,hDf,ha',hb⟩:=codedLaw_frostman C ha ha₁ hg hA hSep s hs hPrice
  exact fun B hB'=>lower_dimH_of_real_frostman _ B hB' s hs hR hD hDf ha' hb

end MultiplicativeConvolutions.CompactSubsystemDimension
