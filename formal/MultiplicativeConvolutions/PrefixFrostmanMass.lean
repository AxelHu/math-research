import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! Separated symbolic prefixes turn the genuine uniform product measure
into Frostman bounds for the coding law. -/
noncomputable section
namespace MultiplicativeConvolutions.PrefixFrostmanMass
open MeasureTheory MeasureTheory.Measure Set Filter Topology Metric
open ProbabilityTheory
open scoped ENNReal NNReal

variable {V : Type*} [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
variable {m : ℕ} [NeZero m]

abbrev symbol (m : ℕ) [NeZero m] : Measure (Fin m) :=
  (PMF.uniformOfFintype (Fin m)).toMeasure
abbrev productLaw (m : ℕ) [NeZero m] : Measure (ℕ → Fin m) :=
  Measure.infinitePi (fun _ : ℕ => symbol m)
def symbolic {n : ℕ} (w : Fin n → Fin m) : Set (ℕ → Fin m) :=
  {x | ∀ i : Fin n,x i=w i}
def fill {n : ℕ} (w : Fin n → Fin m) (i : ℕ) : Fin m :=
  if h : i<n then w ⟨i,h⟩ else 0
theorem mass {n : ℕ} (w : Fin n → Fin m) :
    productLaw m (symbolic w) = (m:ℝ≥0∞)⁻¹^n := by
  have hPi : symbolic w=(Finset.range n : Set ℕ).pi (fun i=>{fill w i}) := by
    ext x
    constructor
    · intro hx i hi
      have h : i<n := Finset.mem_range.mp hi
      simpa [fill,h] using hx ⟨i,h⟩
    · intro hx i
      have h := hx i.val (Finset.mem_range.mpr i.isLt)
      simpa [fill,i.isLt] using h
  rw [hPi,productLaw,infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  have h (i : ℕ) : symbol m {fill w i} = (m:ℝ≥0∞)⁻¹ := by
    rw [symbol,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp [PMF.uniformOfFintype_apply]
  simp only [h,Finset.prod_const,Finset.card_range]

theorem prefix_mass_closedBall (code : (ℕ→Fin m)→V) (hCode : Measurable code)
    (n : ℕ) {r : ℝ} (x : V)
    (hAgree : ∀ u v,dist (code u) (code v)≤2*r → ∀ j : Fin n,u j=v j) :
    ((productLaw m).map code) (closedBall x r)≤(m:ℝ≥0∞)⁻¹^n := by
  rw [Measure.map_apply hCode measurableSet_closedBall]
  by_cases hPre : (code ⁻¹' closedBall x r).Nonempty
  · obtain ⟨w,hw⟩ := hPre
    let w' (i : Fin n) := w i
    have H : code ⁻¹' closedBall x r ⊆ symbolic w' := by
      intro u hu
      have hd : dist (code u) (code w)≤2*r := by
        have hu' : dist (code u) x≤r := hu
        have hw' : dist (code w) x≤r := hw
        exact (dist_triangle_right (code u) (code w) x).trans (by linarith)
      exact hAgree u w hd
    exact (measure_mono H).trans_eq (mass w')
  · rw [Set.not_nonempty_iff_eq_empty.mp hPre,measure_empty]
    exact zero_le _

omit [BorelSpace V] in
theorem frostman_of_prefix_scales (ν : Measure V) [IsProbabilityMeasure ν] {r t s : ℝ}
    (hr : 0<r) (ht : 0<t) (ht₁ : t<1) (hs : 0<s)
    {a : ℝ} (ha : 0≤a) (hPow : a≤t^s)
    (hBall : ∀ (n : ℕ) (x : V),ν (closedBall x (r*t^n)) ≤ ENNReal.ofReal (a^n)) :
    ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ x (ρ : ℝ),0<ρ → ρ≤r → ν (closedBall x ρ)≤C*ENNReal.ofReal (ρ^s) := by
  refine ⟨ENNReal.ofReal ((r*t)^(-s)),ENNReal.ofReal_ne_top,fun x ρ hρ hρr=>?_⟩
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one ht.le ht₁).const_mul r
  rw [mul_zero] at h
  obtain ⟨j,hj⟩ := (h.eventually_lt_const hρ).exists
  have H : ∃ n : ℕ,r*t^n<ρ := ⟨j,hj⟩
  let n := Nat.find H
  have hn : r*t^n<ρ := Nat.find_spec H
  have hn₀ : n≠0 := by
    intro he
    rw [he,pow_zero,mul_one] at hn
    exact (not_lt_of_ge hρr) hn
  have hpred : n-1<n := by omega
  have hup : ρ≤r*t^(n-1) := le_of_not_gt (Nat.find_min H hpred)
  have hlow : r*t*t^(n-1)≤ρ := by
    have E : r*t*t^(n-1)=r*t^n := by
      rw [mul_assoc,←pow_succ']; congr 2; omega
    exact E.trans_le hn.le
  have hR : (a^(n-1))≤(r*t)^(-s)*ρ^s := by
    have H₁ : t^(n-1)≤ρ/(r*t) := (le_div_iff₀ (mul_pos hr ht)).mpr
      (by simpa only [mul_comm (t^(n-1)) (r*t)] using hlow)
    calc
      _ ≤ (t^s)^(n-1) := pow_le_pow_left₀ ha hPow _
      _ = (t^(n-1))^s := by
        rw [←Real.rpow_mul_natCast ht.le,←Real.rpow_natCast_mul ht.le,mul_comm]
      _ ≤ (ρ/(r*t))^s := Real.rpow_le_rpow (by positivity) H₁ hs.le
      _ = _ := by
        rw [div_eq_mul_inv,Real.mul_rpow hρ.le (by positivity),Real.inv_rpow (by positivity),
          Real.rpow_neg (by positivity),mul_comm]
  have hMono : closedBall x ρ ⊆ closedBall x (r*t^(n-1)) := closedBall_subset_closedBall hup
  exact (measure_mono hMono).trans ((hBall (n-1) x).trans
    ((ENNReal.ofReal_le_ofReal hR).trans_eq (by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)])))

end MultiplicativeConvolutions.PrefixFrostmanMass
