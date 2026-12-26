import CutOverlaps.SmoothingKernels
import CutOverlaps.SmoothingMesh

/-! Finite estimates imply the same conclusion for every independent product law. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace ENNReal NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn Regular
namespace Port

universe u
variable {Γ : Type u} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Cone.Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r R M C δ η : ℝ} {D n k : ℕ}

def Estimate (μ : Measure Γ) (D : ℕ) (M C : ℝ) (n : ℕ) : Prop :=
  ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ η : ℝ, 0 < η → ∃ l : ℕ, ∀ R : ℝ, R₀ ≤ R →
    ∀ k : ℕ, l ≤ k → ∀ (ν : Fin k → Measure Γ) [∀ i, IsProbabilityMeasure (ν i)],
      (∀ i, Wide (ν i) R M D) →
      ∀ F : Γ → ℝ, (∫ x, |F x| ∂μ) ≤ 1 → (∀ x y, |F x-F y| ≤ C*R^n * dist x y) →
        |(∫ x, F (List.ofFn x).prod ∂Measure.pi ν) - ∫ x, F x ∂μ| ≤ η

theorem estimate (hm : 1 ≤ M) (hc : 0 < C) {c : ℝ} (pos : 0 < c) (low : Lower μ D c)
    (finite : Cascade.Estimate μ (allowance M c D) C n) :
    Estimate μ D M C n := by
  obtain ⟨R₀,big,plan⟩ := finite
  refine ⟨R₀,big,?_⟩
  intro η pe
  obtain ⟨l,run⟩ := plan η pe
  refine ⟨l,?_⟩
  intro R hR k hk ν _ wide F unit lip
  have Rpos : 0 < R := lt_of_lt_of_le zero_lt_one (big.trans hR)
  have cont := continuous_of_test (c:=C*R^n) (by positivity) lip
  refine close_test (δ:=1/(8*R)) (by positivity) ν (cont.comp continuous_ordered) ?_
  intro s _ ρ meas near
  exact run R hR k hk s (fun i => masses ρ (ν i)) (fun _ => Subtype.val)
    (fun i => law meas (ν i))
    (fun i => quantize (ν i) hm pos low (big.trans hR) (wide i) meas near) F unit lip

end Port
end CutOverlaps.Dictionary.MetricCode
end

/-! In law, the original product is a fixed translate of independent subgroup factors. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace ENNReal NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn Regular
namespace Port

universe u
variable {T : Type u} [Group T] [MetricSpace T] [IsTopologicalGroup T]
    [MeasurableSpace T] [BorelSpace T] [CompactSpace T] {G : Subgroup T}
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {k : ℕ}

omit [MeasurableSpace T] [BorelSpace T] [CompactSpace T] in
theorem continuous_combine (b : Fin k → Bool) (a : Fin k → T) (d : T) :
    Continuous (combine b a d) := by
  have h : Continuous (fun x : Fin k → T => fun i => a i * signed (b i) (x i)) :=
    continuous_pi fun i => ((continuous_signed _).comp (continuous_apply i)).const_mul _
  exact (continuous_ordered.comp h).mul continuous_const

def mixed (b : Fin k → Bool) (a : Fin k → T) (d : T) (ν : Fin k → Measure T) :=
  (Measure.pi ν).map (combine b a d)

instance mixed_prob (b : Fin k → Bool) (a : Fin k → T) (d : T) (ν : Fin k → Measure T)
    [∀ i, IsProbabilityMeasure (ν i)] : IsProbabilityMeasure (mixed b a d ν) :=
  Measure.isProbabilityMeasure_map (continuous_combine b a d).measurable.aemeasurable

def carry (v : T) (x : Fin k → G) := v * (List.ofFn x).prod.val

omit [MeasurableSpace T] [BorelSpace T] [CompactSpace T]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] in
theorem continuous_carry (v : T) : Continuous (carry (k:=k) (G:=G) v) :=
  (continuous_subtype_val.comp continuous_ordered).const_mul _

theorem mixed_eq (b : Fin k → Bool) {a c : Fin k → T} {d : T}
    (ha : ∀ i, a i ∈ Subgroup.normalizer (G : Set T))
    (hd : d ∈ Subgroup.normalizer (G : Set T))
    (hc : ∀ i, c i ∈ Subgroup.normalizer (G : Set T))
    (ν : Fin k → Measure T) [∀ i, IsProbabilityMeasure (ν i)]
    (hs : ∀ i, ∀ᵐ x ∂ν i, (c i)⁻¹*x ∈ G) :
    mixed b a d ν = (Measure.pi (fun i =>
      (ν i).map (chart G (b i) (c i) (rest b a d c i)))).map (carry (combine b a d c)) := by
  let P := fun i => chart G (b i) (c i) (rest b a d c i)
  have meas (i) : Measurable (P i) := chart_measurable G _ _ _
  have good : ∀ᵐ x ∂Measure.pi ν, ∀ i, (c i)⁻¹ * x i ∈ G :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval ν i).ae (hs i)
  have joint : (Measure.pi ν).map (fun x i => P i (x i)) =
      Measure.pi (fun i => (ν i).map (P i)) :=
    Measure.pi_map_pi (fun i => (meas i).aemeasurable)
  have law : Measurable (fun x : Fin k → T => fun i => P i (x i)) :=
    measurable_pi_lambda _ fun i => (meas i).comp (measurable_pi_apply i)
  change _ = (Measure.pi (fun i => (ν i).map (P i))).map _
  rw [←joint,Measure.map_map (continuous_carry _).measurable law,mixed]
  apply Measure.map_congr
  filter_upwards [good] with x hx
  rw [decompose b a c x d]
  change _ = _ * G.subtype (List.ofFn (fun i => P i (x i))).prod
  rw [map_list_prod,List.map_ofFn]
  have eq : G.subtype ∘ (fun i => P i (x i)) =
      (fun i => twist (b i) (c i) (rest b a d c i) (x i)) := by
    funext i
    exact chart_in (b i) (hc i) (rest_mem _ b ha hd hc i) (hx i)
  rw [eq]

end Port
end CutOverlaps.Dictionary.MetricCode
end

/-! From Frobenius balls on a coset to operator balls in the subgroup. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace ENNReal NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn Regular
namespace Port

universe u
variable {K : Type u} [Fintype K] {G : Subgroup (Turn K)}
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]
    {D : ℕ} {R M : ℝ} {ν : Measure (Turn K)} {c t : Turn K}

/-- The original ball condition is imposed only at centers in the specified coset. -/
structure Spread (G : Subgroup (Turn K)) (c : Turn K) (ν : Measure (Turn K))
    (R M : ℝ) (D : ℕ) : Prop where
  support : ∀ᵐ x ∂ν, c⁻¹*x ∈ G
  balls : ∀ x, c⁻¹*x ∈ G → ν.real {z | Whirl.frobenius z x < 1/R} ≤ M/R^D

def inflation (K : Type*) [Fintype K] := max (1:ℝ) (Real.sqrt (Fintype.card K))

theorem inflation_ge (K : Type*) [Fintype K] : 1 ≤ inflation K := le_max_left _ _

omit [MeasurableSpace (Turn K)] [BorelSpace (Turn K)] in
theorem near_twist (b : Bool) (c t x y : Turn K) (hR : 0 < R)
    (e : dist (twist b c t x) y < 1/(inflation K * R)) :
    Whirl.frobenius x (undo b c t y) < 1/R := by
  have pos : 0 < inflation K := zero_lt_one.trans_le (inflation_ge K)
  have eq : dist x (undo b c t y) = dist (twist b c t x) y := by
    rw [←twist_dist b c t x (undo b c t y),twist_undo]
  refine (Whirl.cost _ _).trans_lt ?_
  rw [eq]
  calc
    _ ≤ inflation K * dist (twist b c t x) y :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
    _ < inflation K * (1/(inflation K * R)) := mul_lt_mul_of_pos_left e pos
    _ = 1/R := by field_simp

theorem Spread.pull [IsProbabilityMeasure ν] (h : Spread G c ν R M D)
    (b : Bool) (hc : c ∈ Subgroup.normalizer (G : Set (Turn K)))
    (ht : t ∈ Subgroup.normalizer (G : Set (Turn K))) (hR : 0 < R) :
    Wide (ν.map (chart G b c t)) (inflation K * R) (M * inflation K ^ D) D := by
  intro y
  have pos : 0 < inflation K := zero_lt_one.trans_le (inflation_ge K)
  have center := undo_mem b hc ht y.property
  have cost := h.balls _ center
  rw [show M * inflation K ^ D / (inflation K * R) ^ D = M/R^D by
    rw [mul_pow]; field_simp]
  apply le_trans _ cost
  rw [Measure.real,Measure.map_apply (chart_measurable G b c t) measurableSet_ball]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [h.support] with x hx
  intro close
  have d : dist (chart G b c t x).val y.val < 1/(inflation K * R) := close
  rw [chart_in b hc ht hx] at d
  exact near_twist b c t x y.val hR d

end Port
end CutOverlaps.Dictionary.MetricCode
end

/-! Lipschitz comparisons for signed coset products with interleaved deterministic factors. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace ENNReal NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn Regular
namespace Port

universe u
variable {K : Type u} [Fintype K] {G : Subgroup (Turn K)}
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {D s N m n k : ℕ} {R M C η : ℝ}
variable [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]

open scoped Cone

/-- All estimates use the actual signed product of ambient samples. -/
def Close (μ : Measure G) (c : Turn K) (ν : Measure (Turn K))
    (R C η : ℝ) (n : ℕ) : Prop :=
  (∀ᵐ x ∂ν, c⁻¹*x ∈ G) ∧
    ∀ F : Turn K → ℝ, (∫ g : G, |F (c*g.val)| ∂μ) ≤ 1 →
      (∀ x y, |F x-F y| ≤ C*R^n * dist x y) →
        |(∫ x, F x ∂ν) - ∫ g : G, F (c*g.val) ∂μ| ≤ η

def Cosets (G : Subgroup (Turn K)) [MeasurableSpace G] (μ : Measure G)
    (D : ℕ) (M C : ℝ) (n : ℕ) : Prop :=
  ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ η : ℝ, 0 < η → ∃ l : ℕ, ∀ R : ℝ, R₀ ≤ R →
    ∀ k : ℕ, l ≤ k → ∀ (b : Fin k → Bool) (a : Fin k → Turn K)
      (d : Turn K) (c : Fin k → Turn K),
      (∀ i, a i ∈ Subgroup.normalizer (G : Set (Turn K))) →
      d ∈ Subgroup.normalizer (G : Set (Turn K)) →
      (∀ i, c i ∈ Subgroup.normalizer (G : Set (Turn K))) →
      ∀ (ν : Fin k → Measure (Turn K)) [∀ i, IsProbabilityMeasure (ν i)],
        (∀ i, Spread G (c i) (ν i) R M D) →
        Close μ (combine b a d c) (mixed b a d ν) R C η n

omit [μ.IsHaarMeasure] [IsProbabilityMeasure μ] in
theorem carry_close (v : Turn K) (ν : Fin k → Measure G) {L : ℝ}
    (hc : 0 < C) (hr : 0 < R) (large : C*R^n ≤ L)
    (check : ∀ F : G → ℝ, (∫ g, |F g| ∂μ) ≤ 1 →
      (∀ x y, |F x-F y| ≤ L * dist x y) →
        |(∫ x, F (List.ofFn x).prod ∂Measure.pi ν) - ∫ g, F g ∂μ| ≤ η) :
    Close μ v ((Measure.pi ν).map (carry v)) R C η n := by
  have mc := (continuous_carry (k:=k) (G:=G) v).measurable
  constructor
  · have closed : IsClosed (G : Set (Turn K)) :=
      (isCompact_iff_compactSpace.mpr inferInstance).isClosed
    have event : MeasurableSet {x | v⁻¹*x ∈ G} :=
      closed.measurableSet.preimage (continuous_id.const_mul v⁻¹).measurable
    apply (ae_map_iff mc.aemeasurable event).mpr
    refine Eventually.of_forall fun x => ?_
    rw [carry,inv_mul_cancel_left]
    exact (List.ofFn x).prod.property
  intro F unit lip
  have cf := continuous_of_test (c:=C*R^n) (by positivity) lip
  rw [integral_map mc.aemeasurable cf.aestronglyMeasurable]
  apply check (fun g => F (v*g.val)) unit
  intro x y
  refine (lip _ _).trans ?_
  have dist_eq : dist (v*x.val) (v*y.val) = dist x y := Rotor.left v _ _
  rw [dist_eq]
  exact mul_le_mul_of_nonneg_right large dist_nonneg

end Port
end CutOverlaps.Dictionary.MetricCode
end

/-! From the finite comparison and small-ball Haar estimates to full coset laws. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace ENNReal NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn Regular
namespace Port

universe u
variable {K : Type u} [Fintype K] {G : Subgroup (Turn K)}
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {D s N m n k : ℕ} {R M C η : ℝ}
variable [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]

open scoped Cone

def FiniteEstimates {Γ : Type*} [Group Γ] [MetricSpace Γ] [MeasurableSpace Γ]
    (μ : Measure Γ) : Prop :=
  ∀ (M C : ℝ) (n : ℕ), 1 ≤ M → 0 < C → Cascade.Estimate μ M C n

theorem cosets (balls : Glow.Balls G μ D) (finite : FiniteEstimates μ)
    (hm : 1 ≤ M) (hc : 0 < C) (n : ℕ) : Cosets G μ D M C n := by
  obtain ⟨r,pr,_,_,mass⟩ := balls
  have low : Lower μ D r := fun t ht => (mass t ht).1
  let M' := M * inflation K ^ D
  have hm' : 1 ≤ M' := one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ (inflation_ge K))
  have e := estimate hm' hc pr low (finite (allowance M' r D) C n (le_max_left _ _) hc)
  obtain ⟨R₀,big,plan⟩ := e
  refine ⟨R₀,big,?_⟩
  intro η pe
  obtain ⟨l,run⟩ := plan η pe
  refine ⟨l,?_⟩
  intro R hR k hk b a d c ha hd hc' ν _ wide
  have pos : 0 < R := zero_lt_one.trans_le (big.trans hR)
  have scale : R ≤ inflation K * R := le_mul_of_one_le_left pos.le (inflation_ge K)
  let ρ := fun i => chart G (b i) (c i) (rest b a d c i)
  let pulls := fun i => (ν i).map (ρ i)
  haveI prob (i) : IsProbabilityMeasure (pulls i) :=
    Measure.isProbabilityMeasure_map (chart_measurable G _ _ _).aemeasurable

  have wide' (i) : Wide (pulls i) (inflation K * R) M' D :=
    (wide i).pull (b i) (hc' i) (rest_mem _ b ha hd hc' i) pos
  have bound : C*R^n ≤ C*(inflation K*R)^n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le scale n) hc.le
  rw [mixed_eq b ha hd hc' ν (fun i => (wide i).support)]
  exact carry_close _ pulls hc pos bound (run _ (hR.trans scale) k hk pulls wide')

end Port
end CutOverlaps.Dictionary.MetricCode
end

/-! Translate a kernel row along a coset. Only left invariance is needed to compute its mass. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace ENNReal NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn Regular
namespace Port

universe u
variable {K : Type u} [Fintype K] {G : Subgroup (Turn K)}
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {D s N m n k : ℕ} {R M C η : ℝ}

variable (ζ : Glow.Kernel G μ D s)

theorem kernel_mass (hN : 0 < N) (v : Turn K) (y : G) :
    (∫ g : G, ζ.density N ((v*g.val)⁻¹ * (v*y.val)) ∂μ) = 1 := by
  let f := fun g : G => ζ.density N g.val
  have cf : Continuous f := (ζ.continuous hN).comp continuous_subtype_val
  have shift (w : G) : (∫ g, f (g⁻¹*w) ∂μ) = ∫ g, f g⁻¹ ∂μ := by
    rw [← integral_mul_left_eq_self (fun g => f (g⁻¹*w)) w]
    simp only [mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
  have right (g : G) : (∫ w, f (g⁻¹*w) ∂μ) = 1 :=
    (integral_mul_left_eq_self f g⁻¹).trans (ζ.unit hN)
  have prod : Integrable (Function.uncurry (fun g w : G => f (g⁻¹*w))) (μ.prod μ) :=
    integ _ (cf.comp (continuous_fst.inv.mul continuous_snd))
  calc
    _ = ∫ g, f (g⁻¹*y) ∂μ := by
      simp only [f,mul_inv_rev,mul_assoc,inv_mul_cancel_left,Subgroup.coe_mul,Subgroup.coe_inv]
    _ = ∫ w, ∫ g, f (g⁻¹*w) ∂μ ∂μ := by simp only [shift,integral_const,probReal_univ,one_smul]
    _ = ∫ g, ∫ w, f (g⁻¹*w) ∂μ ∂μ := (integral_integral_swap prod).symm
    _ = 1 := by simp only [right,integral_const,probReal_univ,one_smul]

theorem kernel_abs (hN : 0 < N) (v : Turn K) (y : G) :
    (∫ g : G, |ζ.density N ((v*g.val)⁻¹ * (v*y.val))| ∂μ) = 1 := by
  simp only [abs_of_nonneg (ζ.nonneg hN _),kernel_mass ζ hN v y]

end Port
end CutOverlaps.Dictionary.MetricCode
end

/-! Every fixed real power of R is an admissible smoothing scale. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace ENNReal NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn Regular
namespace Port

variable {R e : ℝ}

theorem degree_cap (hR : 1 ≤ R) (e : ℝ) :
    (⌈R ^ e⌉₊ : ℝ) ≤ 2 * R^⌈e⌉₊ := by
  have pos := zero_lt_one.trans_le hR
  have bound := Real.rpow_le_rpow_of_exponent_le hR (Nat.le_ceil e)
  rw [Real.rpow_natCast] at bound
  exact (Nat.ceil_lt_add_one (Real.rpow_nonneg pos.le e)).le.trans
    (by linarith only [bound,one_le_pow₀ (n:=⌈e⌉₊) hR])

theorem degree_lip (hR : 1 ≤ R) (e : ℝ) (m : ℕ) {C : ℝ} (hc : 0 ≤ C) :
    C*(⌈R ^ e⌉₊ : ℝ)^m ≤ C*2^m*R^(⌈e⌉₊*m) := by
  rw [pow_mul, mul_assoc C, ←mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (degree_cap hR e) m) hc

variable {K : Type*} [Fintype K] {G : Subgroup (Turn K)}
    [MeasurableSpace G] {μ : Measure G}
    {D s : ℕ} (ζ : Glow.Kernel G μ D s)

theorem row_lip (hR : 1 ≤ R) (e : ℝ) (z x y : Turn K) :
    |ζ.density ⌈R ^ e⌉₊ (x⁻¹*z) - ζ.density ⌈R ^ e⌉₊ (y⁻¹*z)| ≤
      ζ.C*2^(D+1)*R^(⌈e⌉₊*(D+1)) * dist x y := by
  have pos := zero_lt_one.trans_le hR
  have hN := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos pos e)
  have cost : dist (x⁻¹*z) (y⁻¹*z) = dist x y :=
    (Rotor.right z x⁻¹ y⁻¹).trans (Whirl.inv_metric x y)
  refine (ζ.lip hN _ _).trans ?_
  rw [cost]
  exact mul_le_mul_of_nonneg_right
    (degree_lip hR e _ (zero_le_one.trans ζ.big)) dist_nonneg

variable [BorelSpace G] [CompactSpace G] [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    [MeasurableSpace (Turn K)] {c : Turn K} {ν : Measure (Turn K)} {η : ℝ}

theorem pointwise (hR : 1 ≤ R)
    (near : Close μ c ν R (ζ.C*2^(D+1)) η (⌈e⌉₊*(D+1))) (y : G) :
    |smoothed ζ ⌈R^e⌉₊ ν (c*y.val)-1| ≤ η := by
  have hN := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans_le hR) e)
  have h := near.2 (fun x => ζ.density ⌈R^e⌉₊ (x⁻¹ * (c*y.val)))
    (kernel_abs ζ hN c y).le (row_lip ζ hR e (c*y.val))
  rw [kernel_mass ζ hN c y] at h
  exact h

end Port
end CutOverlaps.Dictionary.MetricCode
end

/-! Retain the same universal spread constant as for a single application of the kernel. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace ENNReal NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn Regular
namespace Port

universe u
variable {K : Type u} [Fintype K] {G : Subgroup (Turn K)}
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {D s N m n k : ℕ} {R M C η : ℝ}
variable [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]

variable (ζ : Glow.Kernel G μ D s) {e M₀ : ℝ}

/-- The exact spread implication of the preceding kernel lemma, at every radius. -/
def Recovers (ζ : Glow.Kernel G μ D s) (M₀ : ℝ) : Prop :=
  ∀ S : ℝ, 1 ≤ S → ∀ (c : Turn K) (ν : Measure (Turn K)) [IsProbabilityMeasure ν],
    (∀ᵐ x ∂ν, c⁻¹*x ∈ G) →
    (∀ y : G, smoothed ζ ⌈S⌉₊ ν (c*y.val) ≤ 2) →
    ∀ x, c⁻¹*x ∈ G → ν.real {z | Whirl.frobenius z x < 1/S} ≤ M₀/S^D

/-- Both conclusions concern the same input law on the resulting left coset. -/
structure Result (ζ : Glow.Kernel G μ D s) (M₀ S η : ℝ)
    (c : Turn K) (ν : Measure (Turn K)) : Prop where
  unsmoothed : Spread G c ν S M₀ D
  measurable : Measurable (smoothed ζ ⌈S⌉₊ ν)
  exact_law : noise ζ ⌈S⌉₊ ν = (translate μ c).withDensity
    (fun y => ENNReal.ofReal (smoothed ζ ⌈S⌉₊ ν y))
  everywhere : ∀ y : G, smoothed ζ ⌈S⌉₊ ν (c*y.val) ∈ Icc (1-η) (1+η)

  nonnegative : ∀ y, 0 ≤ smoothed ζ ⌈S⌉₊ ν y
  probability : IsProbabilityMeasure (noise ζ ⌈S⌉₊ ν)

theorem recover (balls : Glow.Balls G μ D) :
    ∃ M₀ ≥ (1:ℝ), Recovers ζ M₀ :=
  ζ.spread balls

theorem finish (single : Recovers ζ M₀) (hR : 1 ≤ R) (he : 0 ≤ e) (small : η ≤ 1/2)
    {c : Turn K} {ν : Measure (Turn K)} [IsProbabilityMeasure ν]
    (near : Close μ c ν R (ζ.C*2^(D+1)) η (⌈e⌉₊*(D+1))) :
    Result ζ M₀ (R^e) η c ν := by
  have big := Real.one_le_rpow hR he
  have hN := Nat.ceil_pos.mpr (zero_lt_one.trans_le big)
  have hit (y : G) := abs_le.mp (pointwise ζ hR (e:=e) near y)
  refine ⟨⟨near.1,single _ big c ν near.1 (fun y => ?_)⟩,
    measurable_smoothed ζ hN ν,noise_eq ζ hN c ν near.1,?_,?_,?_⟩
  · linarith only [(hit y).2,small]
  · intro y
    constructor <;> linarith only [(hit y).1,(hit y).2]
  · intro y
    exact integral_nonneg fun _ => ζ.nonneg hN _
  · haveI := kernel_prob ζ hN
    exact Measure.isProbabilityMeasure_map
      (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).measurable.aemeasurable

end Port
end CutOverlaps.Dictionary.MetricCode
end

/-! Uniform coset smoothing at a prescribed polynomial scale. The threshold R₀ is chosen before the accuracy. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace ENNReal NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn Regular
namespace Port

universe u
variable {K : Type u} [Fintype K] {G : Subgroup (Turn K)}
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {D s N m n k : ℕ} {R M C η : ℝ}
variable [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]

variable (ζ : Glow.Kernel G μ D s) {e M₀ : ℝ}

def Products (ζ : Glow.Kernel G μ D s) (M₀ S M R η : ℝ) (k : ℕ) : Prop :=
  ∀ (b : Fin k → Bool) (a : Fin k → Turn K) (d : Turn K) (c : Fin k → Turn K),
    (∀ i, a i ∈ Subgroup.normalizer (G : Set (Turn K))) →
    d ∈ Subgroup.normalizer (G : Set (Turn K)) →
    (∀ i, c i ∈ Subgroup.normalizer (G : Set (Turn K))) →
    ∀ (ν : Fin k → Measure (Turn K)) [∀ i, IsProbabilityMeasure (ν i)],
      (∀ i, Spread G (c i) (ν i) R M D) →
      Result ζ M₀ S η (combine b a d c) (mixed b a d ν)

theorem products (balls : Glow.Balls G μ D) (finite : FiniteEstimates μ)
    (single : Recovers ζ M₀) (he : 0 ≤ e) (hm : 1 ≤ M) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ η : ℝ, 0 < η → η ≤ 1/2 → ∃ l : ℕ,
      ∀ R : ℝ, R₀ ≤ R → ∀ k : ℕ, l ≤ k → Products ζ M₀ (R^e) M R η k := by
  have pos : 0 < ζ.C := zero_lt_one.trans_le ζ.big
  obtain ⟨R₀,big,plan⟩ := cosets balls finite hm (C:=ζ.C*2^(D+1)) (by positivity)
    (⌈e⌉₊*(D+1))
  refine ⟨R₀,big,?_⟩
  intro η pe half
  obtain ⟨l,run⟩ := plan η pe
  refine ⟨l,?_⟩
  intro R hR k hk b a d c ha hd hc ν _ wide
  exact finish ζ single (big.trans hR) he half (run R hR k hk b a d c ha hd hc ν wide)

end Port
end CutOverlaps.Dictionary.MetricCode
end

/-! Changing the order of independent factors by a fixed enumeration. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace ENNReal NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn Regular
namespace Port

universe u v
variable {J : Type u} [Fintype J] {T : Type v} [Group T] [MetricSpace T]
    [IsTopologicalGroup T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T] {k : ℕ}

omit [Group T] [MetricSpace T] [IsTopologicalGroup T] [CompactSpace T] [BorelSpace T] in
theorem permute (π : Fin k ≃ J) (ν : J → Measure T) [∀ i, IsFiniteMeasure (ν i)] :
    (Measure.pi ν).map (fun x => x ∘ π) = Measure.pi (fun i => ν (π i)) := by
  exact (MeasurePreserving.symm _ (measurePreserving_piCongrLeft ν π)).map_eq

theorem permuted (π : Fin k ≃ J) (b : Fin k → Bool) (a : Fin k → T) (d : T)
    (ν : J → Measure T) [∀ i, IsFiniteMeasure (ν i)] :
    (Measure.pi ν).map (fun x => combine b a d (x ∘ π)) =
      mixed b a d (fun i => ν (π i)) := by
  rw [mixed,←permute π ν,Measure.map_map (continuous_combine b a d).measurable
    (measurable_pi_lambda _ fun i => measurable_pi_apply (π i))]
  rfl

theorem permuted_condition {X : J → Type*} [∀ i, MeasurableSpace (X i)]
    (ν : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (ν i)]
    {E : ∀ i, Set (X i)} (positive : Measure.pi ν (univ.pi E) ≠ 0)
    (f : ∀ i, X i → T) (meas : ∀ i, Measurable (f i))
    (π : Fin k ≃ J) (b : Fin k → Bool) (a : Fin k → T) (d : T) :
    (ProbabilityTheory.cond (Measure.pi ν) (univ.pi E)).map
        (fun x => combine b a d (fun i => f (π i) (x (π i)))) =
      mixed b a d (fun i => (ProbabilityTheory.cond (ν (π i)) (E (π i))).map (f (π i))) := by
  haveI prob (i : J) := ProbabilityTheory.cond_isProbabilityMeasure (coordinate_mass positive i)
  have gather : Measurable (fun x : (i : J) → X i => fun i => f i (x i)) :=
    measurable_pi_lambda _ fun i => (meas i).comp (measurable_pi_apply i)
  have order : Measurable (fun x : J → T => combine b a d (x ∘ π)) :=
    (continuous_combine _ _ _).measurable.comp
      (measurable_pi_lambda _ fun i => measurable_pi_apply (π i))
  rw [←permuted π b a d (fun i => (ProbabilityTheory.cond (ν i) (E i)).map (f i)),
    ←condition_image positive f meas,Measure.map_map order gather]
  rfl

end Port
end CutOverlaps.Dictionary.MetricCode
end

/-! The bounds apply conditionally to every positive tuple of labels of independent word laws. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace ENNReal NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn Regular
namespace Port

open ProbabilityTheory

universe u v w z
variable {K : Type u} [Fintype K] {G : Subgroup (Turn K)} [MeasurableSpace G]
    {μ : Measure G} {D s k : ℕ} {ζ : Glow.Kernel G μ D s} {M₀ S M R η : ℝ}
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]
    {J : Type v} [Fintype J] {a : Fin k → Turn K} {d : Turn K}
    (h : Products ζ M₀ S M R η k)

include h

theorem Products.ordered (π : Fin k ≃ J) (b : Fin k → Bool)
    (ha : ∀ i, a i ∈ Subgroup.normalizer (G : Set (Turn K)))
    (hd : d ∈ Subgroup.normalizer (G : Set (Turn K)))
    {c : J → Turn K} (hc : ∀ i, c i ∈ Subgroup.normalizer (G : Set (Turn K)))
    (ν : J → Measure (Turn K)) [∀ i, IsProbabilityMeasure (ν i)]
    (wide : ∀ i, Spread G (c i) (ν i) R M D) :
    Result ζ M₀ S η (combine b a d (c ∘ π))
      ((Measure.pi ν).map (fun x => combine b a d (x ∘ π))) := by
  rw [permuted]
  exact h b a d (c ∘ π) ha hd (fun i => hc (π i)) _ (fun i => wide (π i))

theorem Products.on_events (π : Fin k ≃ J) (b : Fin k → Bool)
    (ha : ∀ i, a i ∈ Subgroup.normalizer (G : Set (Turn K)))
    (hd : d ∈ Subgroup.normalizer (G : Set (Turn K)))
    {X : J → Type w} [∀ i, MeasurableSpace (X i)]
    (ν : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (ν i)]
    {E : ∀ i, Set (X i)} (positive : Measure.pi ν (univ.pi E) ≠ 0)
    (f : ∀ i, X i → Turn K) (meas : ∀ i, Measurable (f i))
    {c : J → Turn K} (hc : ∀ i, c i ∈ Subgroup.normalizer (G : Set (Turn K)))
    (wide : ∀ i, Spread G (c i) ((cond (ν i) (E i)).map (f i)) R M D) :
    Result ζ M₀ S η (combine b a d (c ∘ π))
      ((cond (Measure.pi ν) (univ.pi E)).map
        (fun x => combine b a d (fun i => f (π i) (x (π i))))) := by
  rw [permuted_condition ν positive f meas π b a d]
  haveI prob (i : J) := cond_isProbabilityMeasure (coordinate_mass positive i)
  haveI image (i : Fin k) : IsProbabilityMeasure
      ((cond (ν (π i)) (E (π i))).map (f (π i))) :=
    Measure.isProbabilityMeasure_map (meas _).aemeasurable
  exact h b a d (c ∘ π) ha hd (fun i => hc (π i)) _ (fun i => wide (π i))

/-- The label need not have a measurable space. The word sets may differ in length. -/
theorem Products.words (π : Fin k ≃ J) (b : Fin k → Bool)
    (ha : ∀ i, a i ∈ Subgroup.normalizer (G : Set (Turn K)))
    (hd : d ∈ Subgroup.normalizer (G : Set (Turn K)))
    {X : J → Type w} [∀ i, MeasurableSpace (X i)]
    [∀ i, Countable (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (ν : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (ν i)]
    (f : ∀ i, X i → Turn K) {Λ : J → Type z} (label : ∀ i, X i → Λ i)
    (c : ∀ i, Λ i → Turn K)
    (wide : ∀ i l, ν i {w | label i w = l} ≠ 0 →
      c i l ∈ Subgroup.normalizer (G : Set (Turn K)) ∧
      Spread G (c i l) ((cond (ν i) {w | label i w = l}).map (f i)) R M D)
    (l : ∀ i, Λ i) (positive : Measure.pi ν {x | ∀ i, label i (x i) = l i} ≠ 0) :
    Result ζ M₀ S η (combine b a d (fun i => c (π i) (l (π i))))
      ((cond (Measure.pi ν) {x | ∀ i, label i (x i) = l i}).map
        (fun x => combine b a d (fun i => f (π i) (x (π i))))) := by
  let E := fun i => {w | label i w = l i}
  have eq : {x | ∀ i, label i (x i) = l i} = univ.pi E := by
    ext x
    simp [E,Set.mem_pi]
  rw [eq] at positive ⊢
  have good (i) := wide i (l i) (coordinate_mass positive i)
  exact h.on_events π b ha hd ν positive f (fun i => measurable_of_countable _)
    (c:=fun i => c i (l i)) (fun i => (good i).1) (fun i => (good i).2)

end Port
end CutOverlaps.Dictionary.MetricCode
end

/-! Coset smoothing for every fixed real gain. A single spread constant works for all the gains. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace ENNReal NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn Regular
namespace Port

universe u
variable {K : Type u} [Fintype K] {G : Subgroup (Turn K)}
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {D s N m n k : ℕ} {R M C η : ℝ}
variable [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]

variable (ζ : Glow.Kernel G μ D s)

/-- Apply Products.ordered to any enumeration and Products.words to a positive tuple
of labels. Both use the very same scale and length thresholds. -/
theorem smooth (balls : Glow.Balls G μ D) (finite : FiniteEstimates μ) :
    ∃ M₀ ≥ (1:ℝ), Recovers ζ M₀ ∧
      ∀ e : ℝ, 0 ≤ e → ∀ M : ℝ, 1 ≤ M → ∃ R₀ : ℝ, 1 ≤ R₀ ∧
        ∀ η : ℝ, 0 < η → η ≤ 1/2 → ∃ l : ℕ, ∀ R : ℝ, R₀ ≤ R →
          ∀ k : ℕ, l ≤ k → Products ζ M₀ (R^e) M R η k := by
  obtain ⟨M₀,hm,single⟩ := recover ζ balls
  exact ⟨M₀,hm,single,fun _ he _ hc => products ζ balls finite single he hc⟩

/-- In particular the exponent gain in the smoothing lemma can be taken to be one. -/
theorem sim_ac_spread (balls : Glow.Balls G μ D) (finite : FiniteEstimates μ) :
    ∃ M₀ ≥ (1:ℝ), Recovers ζ M₀ ∧
      ∀ M : ℝ, 1 ≤ M → ∃ R₀ : ℝ, 1 ≤ R₀ ∧
        ∀ η : ℝ, 0 < η → η ≤ 1/2 → ∃ l : ℕ, ∀ R : ℝ, R₀ ≤ R →
          ∀ k : ℕ, l ≤ k → Products ζ M₀ (R^2) M R η k := by
  obtain ⟨M₀,hm,single,all⟩ := smooth ζ balls finite
  refine ⟨M₀,hm,single,?_⟩
  simpa only [Real.rpow_natCast] using all ((2:ℕ):ℝ) (by norm_num)

end Port
end CutOverlaps.Dictionary.MetricCode
end
