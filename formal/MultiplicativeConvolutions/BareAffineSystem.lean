import MultiplicativeConvolutions.OriginalArithmeticProductSet
import MultiplicativeConvolutions.OriginalTheoremOneTwo

/-! Build a compact coding interval directly from arbitrary finite signed affine data. The user of the arithmetic and analytic projection theorems need not exhibit an invariant set, diameter, center, tail estimate, or a coding theorem. -/
noncomputable section
namespace MultiplicativeConvolutions.BareAffineSystem
open Set Filter Metric MeasureTheory Module
open MultiplicativeConvolutions.CompactSubsystemCoding MultiplicativeConvolutions.SeparatedSubsystemCylinders
open MultiplicativeConvolutions.GlobalAnalyticSublevel MultiplicativeConvolutions.OriginalArithmeticProduct
open MultiplicativeConvolutions.ProductObservation MultiplicativeConvolutions.IntegerGridMarginal
open MultiplicativeConvolutions.OriginalTheoremOneTwo MultiplicativeConvolutions.AnalyticActualDifferential
open MultiplicativeConvolutions.CoordinateBallEnergy MultiplicativeConvolutions.TrueCylinderResampling
open MultiplicativeConvolutions.RawCodedDensityCover
variable {m : ℕ} [NeZero m]
def peak (a : Fin m→ℝ) : Fin m := (Finset.exists_max_image Finset.univ (fun i=>|a i|) Finset.univ_nonempty).choose
theorem abs_le_peak (a : Fin m→ℝ) (i : Fin m) : |a i|≤|a (peak a)|:=
  (Finset.exists_max_image Finset.univ (fun j=>|a j|) Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ _)
def scale (b s : Fin m→ℝ) : ℝ:=(1+|b (peak b)|)/(1-|s (peak s)|)
def interval (b s : Fin m→ℝ) : Set ℝ:=Icc (-scale b s) (scale b s)
def invariantCode (b s : Fin m→ℝ) (hs : ∀ j,0 < |s j| ∧ |s j|<1) : CodingData (interval b s) m := by
  let β:=|s (peak s)|
  let R:=scale b s
  have hβ : β<1:=(hs _).2
  have hR : 0<R:=div_pos (by positivity : 0<1+|b (peak b)|) (sub_pos.mpr hβ)
  have hr : R*(1-β)=1+|b (peak b)|:=div_mul_cancel₀ _ (sub_pos.mpr hβ).ne'
  let S (j : Fin m) : Similarity (interval b s):=
    ⟨fun x=>b j+s j*x,|s j|,by
      intro x hx
      have hxx : |x|≤R:=abs_le.mpr hx
      have est : |b j+s j*x|≤|b (peak b)|+β*R:=
        (abs_add_le _ _).trans (add_le_add (abs_le_peak b j) (by rw [abs_mul];exact mul_le_mul (abs_le_peak s j) hxx (abs_nonneg _) (abs_nonneg _)))
      exact abs_le.mp (est.trans (by linarith only [hr])),
    by intro x y;rw [Real.dist_eq,Real.dist_eq,show b j+s j*x-(b j+s j*y)=s j*(x-y) by ring,abs_mul]⟩
  exact ⟨S,0,⟨by linarith, hR.le⟩,isCompact_Icc,β,abs_nonneg _,hβ,fun j=>⟨abs_nonneg _,abs_le_peak s j⟩,
    2*R,by intro x hx y hy;rw [Real.dist_eq,abs_le];change -R≤x ∧ x≤R at hx;change -R≤y ∧ y≤R at hy;constructor <;>linarith [hx.1,hx.2,hy.1,hy.2]⟩

theorem map_formula (b s : Fin m→ℝ) (hs : ∀ j,0 < |s j| ∧ |s j|<1) (j : Fin m) (z : ℝ) :
    ((invariantCode b s hs).S j).map z=b j+s j*z:=rfl
theorem limit_from_zero (b s : Fin m→ℝ) (hs : ∀ j,0 < |s j| ∧ |s j|<1) (w : ℕ→Fin m) :
    Tendsto (fun n=>wordMap (invariantCode b s hs).S n w 0) atTop (nhds ((invariantCode b s hs).code w)):=
  (invariantCode b s hs).prefix_tendsto w

variable {I : Type*} [Fintype I] {n : I→ℕ} [∀ i,NeZero (n i)]
  (b s : ∀ i,Fin (n i)→ℝ) (hs : ∀ i j,0 < |s i j| ∧ |s i j|<1)
  (μ : ∀ i,Measure (Fin (n i))) [∀ i,IsProbabilityMeasure (μ i)]
def laws (i : I):=rawLaw (invariantCode (b i) (s i) (hs i)) (μ i)
theorem bare_product (hp : ∀ i j,0<μ i {j}) (hz : ∀ i,laws b s hs μ i {0}≠1)
    (hd : 1<∑ i,lowerDimension (laws b s hs μ i)) :
    (Measure.pi (laws b s hs μ)).map observation≪volume :=
  arithmetic_product (fun i=>invariantCode (b i) (s i) (hs i)) μ b s (fun i=>map_formula (b i) (s i) (hs i)) hs hp hz hd

variable [DecidableEq I] [Nonempty I] {q : ℕ} [NeZero q]
theorem bare_analytic (hp : ∀ i j,0<μ i {j}) (hn : ∀ i,(laws b s hs μ i).support.Nontrivial)
    {Ω : Set (I→ℝ)} (hΩ : IsOpen Ω) (hcΩ : IsPreconnected Ω) (F : (I→ℝ)→Fin q→ℝ)
    (hF : AnalyticOnNhd ℝ F Ω) (hk : q<Fintype.card I)
    (hrank : ∀ U : Submodule ℝ (EuclideanSpace ℝ I),∃ x∈Ω,finrank ℝ (LinearMap.range ((actual F x).toLinearMap.domRestrict U))=min q (finrank ℝ U))
    (hd : (q:ℝ)<∑ i,lowerDimension (laws b s hs μ i)) :
    ((Measure.pi (laws b s hs μ)).restrict Ω).map (fun x=>eucl (F x))≪volume ∧
      ∃ h : ℕ,1<h ∧ rawAt h (pathLaw μ) (fun w=>eucl (F (fun i=>(invariantCode (b i) (s i) (hs i)).code (w i))))
        {w | (fun i=>(invariantCode (b i) (s i) (hs i)).code (w i))∈Ω} :=
  original_theorem_one_two (fun i=>invariantCode (b i) (s i) (hs i)) μ b s (fun i=>map_formula (b i) (s i) (hs i)) hs hp hn hΩ hcΩ F hF hk hrank hd
end MultiplicativeConvolutions.BareAffineSystem
