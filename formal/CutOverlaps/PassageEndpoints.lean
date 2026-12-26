import CutOverlaps.JunctionCollar
import CutOverlaps.PassageObservation
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.MetricSpace.IsometricSMul

/-! Two-ends interface for weighted deterministic gaps. The bounded Lipschitz estimate holds on one common conull set for all unit tests. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] [MetricSpace K] [IsTopologicalGroup K]
variable [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K]
variable {p : Law A} {U : A → K} {a : A} {ν : Measure (N U)}
variable {ρ : ℕ → Bridge.Ends A → Measure K} {e : ℕ → Bridge.Ends A → ℝ}
variable {n m j k : ℕ}

def phaseLaw (U : A → K) (a : A) (ν : Measure (N U)) (n : ℕ) : Measure K :=
  ν.map (fun t => (U a)^n * t.val)

abbrev independent (p : Law A) := p.pair.fst.prod p.pair.snd

structure TwoEnds (p : Law A) (U : A → K) (a : A) (ν : Measure (N U))
    (ρ : ℕ → Bridge.Ends A → Measure K) (e : ℕ → Bridge.Ends A → ℝ) : Prop where
  finite : ∀ n, ∀ᵐ z ∂independent p, IsFiniteMeasure (ρ n z)
  measurable : ∀ n (D : Set K), MeasurableSet D → Measurable (fun z => ρ n z D)
  weighted : ∀ n (φ : K → ℝ), Measurable φ → (∀ r, φ r ∈ Icc 0 1) →
    ∀ F : Bridge.Ends A → ℝ, Measurable F → (∀ z, F z ∈ Icc 0 1) →
    (∫ x, φ (R U n x) * F (Bridge.ends n x) ∂p.μ) =
      ∫ z, (∫ r, φ r ∂ρ n z) * F z ∂independent p
  integrable : ∀ n, Integrable (e n) (independent p)
  decay : Tendsto (fun n => ∫ z, e n z ∂independent p) atTop (𝓝 0)
  bound : ∀ n, ∀ᵐ z ∂independent p, ∀ φ : K → ℝ, (∀ r, |φ r| ≤ 1) → LipschitzWith 1 φ →
    |(∫ r, φ r ∂ρ n z) - ∫ r, φ r ∂phaseLaw U a ν n| ≤ e n z

end CutOverlaps.History.Junction.Rotor
end

/-! The integrated mass of each random rotation measure is exactly one. Fixed tests are measurable and satisfy the expected deterministic bound. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] [MetricSpace K] [IsTopologicalGroup K]
variable [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K]
variable {p : Law A} {U : A → K} {a : A} {ν : Measure (N U)}
variable {ρ : ℕ → Bridge.Ends A → Measure K} {e : ℕ → Bridge.Ends A → ℝ}
variable {n m j k : ℕ}

omit [MeasurableSpace A] in
theorem phase_m (U : A → K) (a : A) (n : ℕ) :
    Measurable (fun t : N U => (U a)^n * t.val) :=
  (continuous_const.mul continuous_subtype_val).measurable

instance phase_probability (U : A → K) (a : A) (ν : Measure (N U))
    [IsProbabilityMeasure ν] (n : ℕ) : IsProbabilityMeasure (phaseLaw U a ν n) :=
  Measure.isProbabilityMeasure_map (phase_m U a n).aemeasurable

theorem bounded_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} {C : ℝ} (b : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂μ| ≤ C * μ.real univ := by
  rw [←Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const
    (ae_of_all _ (fun x => by rw [Real.norm_eq_abs]; exact b x))

theorem unit_average {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (b : ∀ x, f x ∈ Icc 0 1) : (∫ x, f x ∂μ) ∈ Icc 0 1 := by
  refine ⟨integral_nonneg (fun x => (b x).1),?_⟩
  apply (le_abs_self _).trans
  simpa using (bounded_integral (μ := μ)
    (fun x => (abs_of_nonneg (b x).1).le.trans (b x).2))

namespace TwoEnds
omit [BorelSpace K]

variable (h : TwoEnds p U a ν ρ e)
include h

theorem mass (n : ℕ) : (∫ z, (ρ n z).real univ ∂independent p) = 1 := by
  have g := h.weighted n (fun _ => 1) measurable_const
    (fun _ => ⟨zero_le_one,le_rfl⟩) (fun _ => 1) measurable_const
    (fun _ => ⟨zero_le_one,le_rfl⟩)
  simpa only [integral_const,smul_eq_mul,mul_one,probReal_univ] using g.symm

theorem mass_integrable (n : ℕ) : Integrable (fun z => (ρ n z).real univ) (independent p) := by
  by_contra v
  exact one_ne_zero ((h.mass n).symm.trans (integral_undef v))

theorem eval_m (n : ℕ) {φ : K → ℝ} (m : Measurable φ) :
    Measurable (fun z => ∫ r, φ r ∂ρ n z) := by
  let κ : Kernel (Bridge.Ends A) K :=
    ⟨ρ n,Measure.measurable_of_measurable_coe _ (h.measurable n)⟩
  exact (m.stronglyMeasurable.integral_kernel (κ := κ)).measurable

theorem eval_integrable (n : ℕ) {φ : K → ℝ} (m : Measurable φ) {C : ℝ}
    (b : ∀ r, |φ r| ≤ C) :
    Integrable (fun z => ∫ r, φ r ∂ρ n z) (independent p) := by
  refine ((h.mass_integrable n).const_mul C).mono' (h.eval_m n m).aestronglyMeasurable ?_
  filter_upwards [h.finite n] with z hz
  letI := hz
  rw [Real.norm_eq_abs]
  exact bounded_integral b

end TwoEnds

end CutOverlaps.History.Junction.Rotor
end

/-! An infimal convolution on a compact metric space supplies a scaled unit Lipschitz approximation. The same scaling works for every isometric translate. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] [MetricSpace K] [IsTopologicalGroup K]
variable [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K]
variable {p : Law A} {U : A → K} {a : A} {ν : Measure (N U)}
variable {ρ : ℕ → Bridge.Ends A → Measure K} {e : ℕ → Bridge.Ends A → ℝ}
variable {n m j k : ℕ}

variable {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] {φ : X → ℝ}

theorem uniform_bound (c : Continuous φ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |φ x| ≤ B := by
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty c.abs.continuousOn
  exact ⟨_,abs_nonneg (φ y),fun x => hy (mem_univ x)⟩

theorem envelope (c : Continuous φ) {δ : ℝ} (pos : 0 < δ) :
    ∃ (L : ℝ) (f : X → ℝ), 0 < L ∧ (∀ x, |f x| ≤ L) ∧
      (∀ x y, dist (f x) (f y) ≤ L * dist x y) ∧ (∀ x, |φ x - f x| ≤ δ) := by
  obtain ⟨B,nn,b⟩ := uniform_bound c
  obtain ⟨d,hd,close⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous c) δ pos
  let C := (2 * B + 1) / d
  have pc : 0 < C := by unfold C; positivity
  let G := fun x y => φ y + C * dist x y
  have mins (x : X) : ∃ y, ∀ z, G x y ≤ G x z := by
    obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn
      univ_nonempty (f := G x) (by unfold G; fun_prop)
    exact ⟨y,fun z => hy (mem_univ z)⟩
  choose y m using mins
  let f := fun x => G x (y x)
  have low (x : X) : φ (y x) ≤ f x :=
    le_add_of_nonneg_right (mul_nonneg pc.le dist_nonneg)
  have high (x : X) : f x ≤ φ x := by simpa [f,G] using m x x
  have diff (x z : X) : f x - f z ≤ C * dist x z := by
    have u : f x ≤ G x (y z) := m x (y z)
    have v := mul_le_mul_of_nonneg_left (dist_triangle x z (y z)) pc.le
    rw [mul_add] at v
    unfold f G at u ⊢
    linarith only [u,v]
  refine ⟨max B C, f, pc.trans_le (le_max_right _ _),?_,?_,?_⟩
  · intro x
    refine (abs_le.mpr ⟨(abs_le.mp (b (y x))).1.trans (low x),
      (high x).trans (le_abs_self _ |>.trans (b x))⟩).trans (le_max_left _ _)
  · intro x z
    rw [Real.dist_eq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right B C) dist_nonneg)
    exact abs_sub_le_iff.mpr ⟨diff x z, by rw [dist_comm]; exact diff z x⟩
  intro x
  rw [abs_of_nonneg (sub_nonneg.mpr (high x))]
  have h : dist x (y x) < d := by
    by_contra! h
    have big : 2 * B + 1 ≤ C * dist x (y x) :=
      (div_mul_cancel₀ _ hd.ne').symm.le.trans (mul_le_mul_of_nonneg_left h pc.le)
    have w := high x
    change φ (y x) + C * dist x (y x) ≤ φ x at w
    linarith only [big,w,(abs_le.mp (b (y x))).1,(abs_le.mp (b x)).2]
  have v := close h
  rw [Real.dist_eq] at v
  exact (sub_le_sub_left (low x) _).trans ((le_abs_self _).trans v.le)

theorem smooth (c : Continuous φ) {δ : ℝ} (pos : 0 < δ) :
    ∃ (L : ℝ) (f : X → ℝ), 0 < L ∧ (∀ x, |f x| ≤ 1) ∧ LipschitzWith 1 f ∧
      (∀ x, |φ x - L * f x| ≤ δ) := by
  obtain ⟨L,f,l,b,d,a⟩ := envelope c pos
  refine ⟨L,fun x => f x / L,l,?_,LipschitzWith.of_dist_le_mul ?_,?_⟩
  · intro x
    rw [abs_div,abs_of_pos l,div_le_iff₀ l,one_mul]
    exact b x
  · intro x y
    rw [NNReal.coe_one,one_mul,Real.dist_eq,←sub_div,abs_div,abs_of_pos l,div_le_iff₀ l,
      mul_comm,←Real.dist_eq]
    exact d x y
  intro x
  rw [mul_div_cancel₀ _ l.ne']
  exact a x

end CutOverlaps.History.Junction.Rotor
end

/-! Every word of a given length has the same image in the quotient by the closed normal subgroup of differences. The nonnegative powers of the common image meet every nonempty open target in the original group, up to this subgroup. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] [MetricSpace K] [IsTopologicalGroup K]
variable [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K]
variable {p : Law A} {U : A → K} {a : A} {ν : Measure (N U)}
variable {ρ : ℕ → Bridge.Ends A → Measure K} {e : ℕ → Bridge.Ends A → ℝ}
variable {n m j k : ℕ}

def wordValue (U : A → K) {n : ℕ} (w : Word A n) : K := ((List.ofFn w).map U).prod

abbrev angle (U : A → K) (a : A) : K ⧸ N U := QuotientGroup.mk' (N U) (U a)

omit [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K] in
theorem angle_eq (U : A → K) (a b : A) : angle U a = angle U b := by
  apply QuotientGroup.eq_iff_div_mem.mpr
  rw [div_eq_mul_inv]
  apply (Subgroup.le_topologicalClosure (Subgroup.normalClosure (differences U)))
  exact Subgroup.subset_normalClosure ⟨(a,b),rfl⟩

omit [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K] in
theorem word_angle (U : A → K) (a : A) (w : Word A n) :
    QuotientGroup.mk' (N U) (wordValue U w) = angle U a ^ n := by
  have l (v : List A) :
      QuotientGroup.mk' (N U) (v.map U).prod = angle U a ^ v.length := by
    induction v with
    | nil => simp
    | cons i t ih =>
      rw [List.map_cons,List.prod_cons,map_mul,ih,List.length_cons,pow_succ']
      exact congrArg (· * _) (angle_eq U i a)
  simpa only [wordValue,List.length_ofFn] using l (List.ofFn w)

omit [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K] in
theorem semigroup_angle (U : A → K) (a : A) {x : K}
    (hx : x ∈ Submonoid.closure (range U)) :
    ∃ n : ℕ, QuotientGroup.mk' (N U) x = angle U a ^ n := by
  induction hx using Submonoid.closure_induction with
  | mem x h =>
    obtain ⟨b,rfl⟩ := h
    exact ⟨1,by rw [pow_one]; exact angle_eq U b a⟩
  | one => exact ⟨0,by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m,u⟩ := hx
    obtain ⟨n,v⟩ := hy
    exact ⟨m+n,by rw [map_mul,u,v,pow_add]⟩

omit [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K] in
theorem open_offset [CompactSpace K] (U : A → K) (a : A)
    (gen : Dense (Subgroup.closure (range U) : Set K)) {O : Set K}
    (op : IsOpen O) (ne : O.Nonempty) :
    ∃ s : ℕ, ((O ∩ N U).Nonempty → s = 0) ∧
      ∃ t : N U, (U a)^s * t.val ∈ O := by
  by_cases hit : (O ∩ N U).Nonempty
  · obtain ⟨x,xo,xn⟩ := hit
    exact ⟨0,fun _ => rfl,⟨x,xn⟩,by simpa using xo⟩
  obtain ⟨x,hx,xo⟩ := (dense_submonoidClosure_iff_subgroupClosure.mpr gen).exists_mem_open op ne
  obtain ⟨s,hs⟩ := semigroup_angle U a hx
  have eq : QuotientGroup.mk' (N U) ((U a)^s) = QuotientGroup.mk' (N U) x := by
    rw [map_pow,hs]
  refine ⟨s,fun u => (hit u).elim,⟨_,QuotientGroup.eq.mp eq⟩,?_⟩
  simpa using xo

end CutOverlaps.History.Junction.Rotor
end

/-! An integrable majorant, uniform over all isometric translations chosen after observing the ends. No boundedness assumption is made on the two-ends density. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] [MetricSpace K] [IsTopologicalGroup K]
variable [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K]
variable {p : Law A} {U : A → K} {a : A} {ν : Measure (N U)}
variable {ρ : ℕ → Bridge.Ends A → Measure K} {e : ℕ → Bridge.Ends A → ℝ}
variable {n m j k : ℕ}

variable [CompactSpace K] {φ : K → ℝ} {δ L : ℝ}

omit [Group K] [IsTopologicalGroup K] in
theorem integral_approx (c : Continuous φ) {f : K → ℝ} (d : Continuous f)
    (b : ∀ x, |φ x - L * f x| ≤ δ) (μ : Measure K) [IsFiniteMeasure μ] :
    |(∫ x, φ x ∂μ) - L * ∫ x, f x ∂μ| ≤ δ * μ.real univ := by
  have h : Integrable φ μ := c.integrable_of_hasCompactSupport (.of_compactSpace _)
  have i : Integrable f μ := d.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [←integral_const_mul,←integral_sub h (i.const_mul _)]
  exact bounded_integral b

namespace TwoEnds

variable [IsProbabilityMeasure ν] (h : TwoEnds p U a ν ρ e)
include h

theorem translated_bound (c : Continuous φ) {f : K → ℝ} (l : 0 < L)
    (b : ∀ x, |f x| ≤ 1) (d : LipschitzWith 1 f)
    (ap : ∀ x, |φ x - L * f x| ≤ δ) (n : ℕ) :
    ∀ᵐ z ∂independent p, ∀ T : K → K, Isometry T →
      |(∫ r, φ (T r) ∂ρ n z) - ∫ r, φ (T r) ∂phaseLaw U a ν n| ≤
        δ * ((ρ n z).real univ + 1) + L * e n z := by
  filter_upwards [h.finite n,h.bound n] with z hz ez
  letI := hz
  intro T it
  have lip : LipschitzWith 1 (f ∘ T) := by simpa using d.comp it.lipschitz
  have q := integral_approx (c.comp it.continuous) lip.continuous (fun r => ap (T r))
  have u := abs_le.mp (q (ρ n z))
  have v := q (phaseLaw U a ν n)
  rw [probReal_univ,mul_one] at v
  have t := abs_le.mp (ez (f ∘ T) (fun r => b (T r)) lip)
  have lo := mul_le_mul_of_nonneg_left t.1 l.le
  have hi := mul_le_mul_of_nonneg_left t.2 l.le
  simp only [Function.comp_apply] at u v lo hi
  rw [abs_le] at v ⊢
  constructor <;> linarith only [u.1,u.2,v.1,v.2,lo,hi]

theorem majorant (c : Continuous φ) (pos : 0 < δ) :
    ∀ᶠ n in atTop, ∃ G : Bridge.Ends A → ℝ, Integrable G (independent p) ∧
      (∫ z, G z ∂independent p) < δ ∧
      ∀ᵐ z ∂independent p, ∀ T : K → K, Isometry T →
        |(∫ r, φ (T r) ∂ρ n z) - ∫ r, φ (T r) ∂phaseLaw U a ν n| ≤ G z := by
  obtain ⟨L,f,l,b,d,ap⟩ := smooth c (show 0 < δ/4 by linarith)
  have lim := h.decay.const_mul L
  rw [mul_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds (show 0 < δ/2 by linarith))] with n hn
  have i : Integrable (fun z => (δ/4) * ((ρ n z).real univ + 1)) (independent p) :=
    ((h.mass_integrable n).add (integrable_const (1:ℝ))).const_mul (δ/4)
  have k := (h.integrable n).const_mul L
  refine ⟨fun z => (δ/4) * ((ρ n z).real univ + 1) + L * e n z,i.add k,?_,h.translated_bound c l b d ap n⟩
  rw [integral_add i k,integral_const_mul,integral_const_mul,
    integral_add (h.mass_integrable n) (integrable_const _),h.mass]
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul]
  linarith only [hn]

end TwoEnds

end CutOverlaps.History.Junction.Rotor
end

/-! Translated Haar probabilities depend only on the coset. Conjugation by an ambient group element preserves Haar probability on the normal subgroup. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] [MetricSpace K] [IsTopologicalGroup K]
variable [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K]
variable {p : Law A} {U : A → K} {a : A} {ν : Measure (N U)}
variable {ρ : ℕ → Bridge.Ends A → Measure K} {e : ℕ → Bridge.Ends A → ℝ}
variable {n m j k : ℕ}

def translate (U : A → K) (ν : Measure (N U)) (g : K) :=
  ν.map (fun t => g * t.val)

omit [MeasurableSpace A] in
theorem translate_m (U : A → K) (g : K) : Measurable (fun t : N U => g * t.val) :=
  (continuous_const.mul continuous_subtype_val).measurable

instance translate_probability (U : A → K) (ν : Measure (N U))
    [IsProbabilityMeasure ν] (g : K) : IsProbabilityMeasure (translate U ν g) :=
  Measure.isProbabilityMeasure_map (translate_m U g).aemeasurable

omit [MeasurableSpace A] in
theorem translate_eq (U : A → K) (ν : Measure (N U)) [ν.IsHaarMeasure] {g k : K}
    (same : QuotientGroup.mk' (N U) g = QuotientGroup.mk' (N U) k) :
    translate U ν g = translate U ν k := by
  let h : N U := ⟨g⁻¹*k,QuotientGroup.eq.mp same⟩
  have mp := measurePreserving_mul_left ν h
  change ν.map (fun t => g*t.val) = ν.map (fun t => k*t.val)
  nth_rw 1 [←mp.map_eq]
  rw [Measure.map_map (translate_m U g) mp.measurable]
  congr 1
  funext t
  change g * (g⁻¹*k * t.val) = k*t.val
  group

def twist (U : A → K) (k : K) : N U →* N U where
  toFun t := ⟨k⁻¹ * t.val * k,(normal U).conj_mem' _ t.property _⟩
  map_one' := by ext; simp
  map_mul' x y := by
    ext
    change k⁻¹ * (x.val*y.val) * k = k⁻¹ * x.val * k * (k⁻¹ * y.val * k)
    group

omit [MeasurableSpace A] in
theorem twist_preserves [CompactSpace K] (U : A → K) (ν : Measure (N U)) [ν.IsHaarMeasure]
    (k : K) : MeasurePreserving (twist U k) ν ν := by
  letI : CompactSpace (N U) := isCompact_iff_compactSpace.mp (closed U).isCompact
  refine MonoidHom.measurePreserving ?_ ?_ rfl
  · apply Continuous.subtype_mk
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  intro x
  refine ⟨twist U k⁻¹ x,?_⟩
  ext
  change k⁻¹ * ((k⁻¹)⁻¹ * x.val * k⁻¹) * k = x.val
  group

omit [MeasurableSpace A] in
theorem translate_both [CompactSpace K] (U : A → K) (ν : Measure (N U)) [ν.IsHaarMeasure]
    (g k l : K) :
    (translate U ν g).map (fun x => k*x*l) = translate U ν (k*g*l) := by
  have mp := twist_preserves U ν l
  have mb : Measurable (fun x : K => k*x*l) :=
    ((continuous_const.mul continuous_id).mul continuous_const).measurable
  unfold translate
  nth_rw 2 [←mp.map_eq]
  rw [Measure.map_map mb (translate_m U g), Measure.map_map (translate_m U _) mp.measurable]
  congr 1
  funext x
  change k*(g*x.val)*l = k*g*l*(l⁻¹*x.val*l)
  group

end CutOverlaps.History.Junction.Rotor
end

/-! The cost of discarding one bridge is the L¹ discrepancy of its weighted density. This controls all bounded measurable tests on both infinite ends, with the constant uniform in those tests. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] [MetricSpace K] [IsTopologicalGroup K]
variable [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K]
variable {p : Law A} {U : A → K} {a : A} {ν : Measure (N U)}
variable {ρ : ℕ → Bridge.Ends A → Measure K} {e : ℕ → Bridge.Ends A → ℝ}
variable {n m j k : ℕ}

def discrepancy (p : Law A) (U : A → K) (a : A) (ν : Measure (N U))
    (ρ : ℕ → Bridge.Ends A → Measure K) (φ : K → ℝ) (n : ℕ) :=
  ∫ z, |(∫ r, φ r ∂ρ n z) - ∫ r, φ r ∂phaseLaw U a ν n| ∂independent p

variable {φ : K → ℝ} {δ : ℝ}

omit [BorelSpace K] in
theorem discrepancy_nn (p : Law A) (U : A → K) (a : A) (ν : Measure (N U))
    (ρ : ℕ → Bridge.Ends A → Measure K) (φ : K → ℝ) (n : ℕ) :
    0 ≤ discrepancy p U a ν ρ φ n := integral_nonneg fun _ => abs_nonneg _

theorem unit_abs {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : |x| ≤ 1 :=
  (abs_of_nonneg h.1).le.trans h.2

namespace TwoEnds

variable (h : TwoEnds p U a ν ρ e)
include h

omit [BorelSpace K] in
theorem single (n : ℕ) (m : Measurable φ) (b : ∀ r, φ r ∈ Icc 0 1)
    {F : Bridge.Ends A → ℝ} (mf : Measurable F) (bf : ∀ z, F z ∈ Icc 0 1) :
    |(∫ x, φ (R U n x) * F (Bridge.ends n x) ∂p.μ) -
        (∫ r, φ r ∂phaseLaw U a ν n) * ∫ z, F z ∂independent p| ≤
      discrepancy p U a ν ρ φ n := by
  let c := ∫ r, φ r ∂phaseLaw U a ν n
  have i := h.eval_integrable n m (fun x => unit_abs (b x))
  have j : Integrable F (independent p) := Bridge.unit_int mf (fun z => unit_abs (bf z))
  have k := i.mul_bdd mf.aestronglyMeasurable (c := 1)
    (ae_of_all _ (fun z => by rw [Real.norm_eq_abs]; exact unit_abs (bf z)))
  rw [h.weighted n φ m b F mf bf,←integral_const_mul,←integral_sub k (j.const_mul c)]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (k.sub' (j.const_mul c)).abs (i.sub' (integrable_const c)).abs ?_)
  intro z
  simp only [←sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (unit_abs (bf z))

variable [CompactSpace K] [IsProbabilityMeasure ν]

theorem small (c : Continuous φ) : Tendsto (discrepancy p U a ν ρ φ) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun y hy => Eventually.of_forall (fun n => hy.trans_le (discrepancy_nn _ _ _ _ _ _ n)),?_⟩
  intro y hy
  obtain ⟨B,_,b⟩ := uniform_bound c
  filter_upwards [h.majorant c hy] with n hn
  obtain ⟨G,i,l,a⟩ := hn
  have j := h.eval_integrable n c.measurable b
  refine lt_of_le_of_lt (integral_mono_ae (j.sub' (integrable_const _)).abs i ?_) l
  filter_upwards [a] with z hz
  exact hz id isometry_id

end TwoEnds

end CutOverlaps.History.Junction.Rotor
end

/-! The law translated to a coset is well-defined without choosing a continuous section. Its average on each continuous test varies continuously in the quotient topology. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] [MetricSpace K] [IsTopologicalGroup K]
variable [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K]
variable {p : Law A} {U : A → K} {a : A} {ν : Measure (N U)}
variable {ρ : ℕ → Bridge.Ends A → Measure K} {e : ℕ → Bridge.Ends A → ℝ}
variable {n m j k : ℕ}

def cosetLaw (U : A → K) (ν : Measure (N U)) (c : K ⧸ N U) :=
  translate U ν ((QuotientGroup.mk'_surjective (N U) c).choose)

instance coset_probability (U : A → K) (ν : Measure (N U))
    [IsProbabilityMeasure ν] (c : K ⧸ N U) : IsProbabilityMeasure (cosetLaw U ν c) := by
  unfold cosetLaw
  infer_instance

omit [MeasurableSpace A] in
theorem coset_mk (U : A → K) (ν : Measure (N U)) [ν.IsHaarMeasure] (g : K) :
    cosetLaw U ν (QuotientGroup.mk' (N U) g) = translate U ν g :=
  translate_eq U ν (QuotientGroup.mk'_surjective (N U) _).choose_spec

omit [MeasurableSpace A] in
theorem coset_power (U : A → K) (a : A) (ν : Measure (N U)) [ν.IsHaarMeasure] (n : ℕ) :
    cosetLaw U ν (angle U a ^ n) = phaseLaw U a ν n := by
  unfold angle
  rw [←map_pow,coset_mk]
  rfl

variable [CompactSpace K] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] {φ : K → ℝ}
omit [MeasurableSpace A]

theorem coset_continuous (ν : Measure (N U)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (c : Continuous φ) : Continuous (fun v => ∫ x, φ x ∂cosetLaw U ν v) := by
  apply (QuotientGroup.isQuotientMap_mk (N U)).continuous_iff.mpr
  change Continuous (fun g => ∫ x, φ x ∂cosetLaw U ν (QuotientGroup.mk' (N U) g))
  have e (g : K) : (∫ x, φ x ∂cosetLaw U ν (QuotientGroup.mk' (N U) g)) =
      ∫ t, φ (g*t.val) ∂ν := by
    rw [coset_mk,translate,integral_map (translate_m U g).aemeasurable
      c.measurable.aestronglyMeasurable]
  simp_rw [e]
  obtain ⟨B,_,b⟩ := uniform_bound c
  apply continuous_of_dominated (bound := fun _ => B) _ _ (integrable_const _)
  · exact ae_of_all _ (fun t => c.comp (continuous_id.mul continuous_const))
  · exact fun g => (c.comp (continuous_const.mul continuous_subtype_val)).measurable.aestronglyMeasurable
  intro x
  exact ae_of_all _ (fun t => by rw [Real.norm_eq_abs]; exact b _)

theorem phase_weak (ν : Measure (N U)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    {j : ℕ → ℕ} {v : K ⧸ N U}
    (lim : Tendsto (fun k => angle U a ^ (j k)) atTop (𝓝 v)) (c : Continuous φ) :
    Tendsto (fun k => ∫ r, φ r ∂phaseLaw U a ν (j k)) atTop
      (𝓝 (∫ r, φ r ∂cosetLaw U ν v)) := by
  have l := ((coset_continuous ν c).tendsto v).comp lim
  simp only [Function.comp_def,coset_power] at l
  exact l

omit [MeasurableSpace K] [BorelSpace K] in
theorem return_powers (U : A → K) (a : A) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
      Tendsto (fun k => angle U a ^ j k) atTop (𝓝 1) := by
  have near (k : ℕ) : ∃ n ≥ k, dist ((U a)^n) 1 < 1 / ((k:ℝ) + 1) := by
    have h : ∀ᶠ x : K in 𝓝 1, dist x 1 < 1 / ((k:ℝ)+1) :=
      Metric.ball_mem_nhds _ (by positivity)
    exact frequently_atTop.mp ((mapClusterPt_one_atTop_pow _).frequently h) k
  choose j ge close using near
  have l : Tendsto (fun k => (U a)^(j k)) atTop (𝓝 1) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => dist_nonneg) (fun k => (close k).le)
  refine ⟨j,tendsto_atTop_mono ge tendsto_id,?_⟩
  have c : Continuous (QuotientGroup.mk' (N U)) := QuotientGroup.continuous_mk
  simpa only [Function.comp_def,map_pow,map_one] using (c.tendsto 1).comp l

end CutOverlaps.History.Junction.Rotor
end

/-! Prescribed end pieces of arbitrary lengths chosen measurably from both ends. The same error bound handles all choices and all lengths simultaneously. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] [MetricSpace K] [IsTopologicalGroup K]
variable [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K]
variable {p : Law A} {U : A → K} {a : A} {ν : Measure (N U)}
variable {ρ : ℕ → Bridge.Ends A → Measure K} {e : ℕ → Bridge.Ends A → ℝ}
variable {n m j k : ℕ}

variable [CompactSpace K] {s t : ℕ} {φ : K → ℝ}

omit [MeasurableSpace A] in
theorem word_translate (U : A → K) (a : A) (ν : Measure (N U)) [ν.IsHaarMeasure]
    (n : ℕ) (v : Word A s) (w : Word A t) :
    (phaseLaw U a ν n).map (fun x => wordValue U v * x * wordValue U w) =
      phaseLaw U a ν (n+s+t) := by
  change (translate U ν ((U a)^n)).map _ = translate U ν ((U a)^(n+s+t))
  rw [translate_both]
  apply translate_eq
  rw [map_mul,map_mul,word_angle U a,word_angle U a,map_pow,map_pow]
  change angle U a ^ s * angle U a ^ n * angle U a ^ t = angle U a ^ (n+s+t)
  rw [←pow_add,←pow_add,Nat.add_comm s n]

omit [MeasurableSpace A] in
theorem integral_translate (U : A → K) (a : A) (ν : Measure (N U)) [ν.IsHaarMeasure]
    (c : Continuous φ) (n : ℕ) (v : Word A s) (w : Word A t) :
    (∫ r, φ (wordValue U v * r * wordValue U w) ∂phaseLaw U a ν n) =
      ∫ r, φ r ∂phaseLaw U a ν (n+s+t) := by
  have m : Measurable (fun x => wordValue U v * x * wordValue U w) :=
    ((continuous_const.mul continuous_id).mul continuous_const).measurable
  rw [←word_translate U a ν n v w,integral_map m.aemeasurable c.measurable.aestronglyMeasurable]

namespace TwoEnds

variable (h : TwoEnds p U a ν ρ e) [Countable A] [MeasurableSingletonClass A]
include h

omit [CompactSpace K] in
theorem prescribed_m (c : Continuous φ) (n : ℕ)
    {v : Bridge.Ends A → Word A s} {w : Bridge.Ends A → Word A t}
    (mv : Measurable v) (mw : Measurable w) :
    Measurable (fun z => ∫ r, φ (wordValue U (v z) * r * wordValue U (w z)) ∂ρ n z) := by
  let Q := fun i : Bridge.Ends A × (Word A s × Word A t) =>
    ∫ r, φ (wordValue U i.2.1 * r * wordValue U i.2.2) ∂ρ n i.1
  have m : Measurable Q := by
    apply measurable_from_prod_countable_left
    intro i
    have m : Continuous (fun r => φ (wordValue U i.1 * r * wordValue U i.2)) := by fun_prop
    exact h.eval_m n m.measurable
  exact m.comp (measurable_id.prodMk (mv.prodMk mw))

variable [ν.IsHaarMeasure] [IsProbabilityMeasure ν] [IsIsometricSMul K K]
    [IsIsometricSMul Kᵐᵒᵖ K]

theorem prescribed (c : Continuous φ) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ n in atTop, ∀ s t : ℕ, ∀ v : Bridge.Ends A → Word A s,
      ∀ w : Bridge.Ends A → Word A t, Measurable v → Measurable w →
      let E := fun z =>
        |(∫ r, φ (wordValue U (v z) * r * wordValue U (w z)) ∂ρ n z) -
          ∫ r, φ r ∂phaseLaw U a ν (n+s+t)|
      Integrable E (independent p) ∧ (∫ z, E z ∂independent p) < δ := by
  filter_upwards [h.majorant c pos] with n hn
  obtain ⟨G,i,l,b⟩ := hn
  intro s t v w mv mw E
  have m : Measurable E :=
    continuous_abs.measurable.comp ((h.prescribed_m c n mv mw).sub measurable_const)
  have ub : E ≤ᶠ[ae (independent p)] G := by
    filter_upwards [b] with z hz
    have iso := (isometry_mul_right (wordValue U (w z))).comp
      (isometry_mul_left (wordValue U (v z)))
    unfold E
    rw [←integral_translate U a ν c n (v z) (w z)]
    exact hz _ iso
  have it : Integrable E (independent p) := by
    apply i.mono' m.aestronglyMeasurable
    filter_upwards [ub] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ E z from abs_nonneg _)]
    exact hz
  exact ⟨it,(integral_mono_ae it i ub).trans_lt l⟩

end TwoEnds

end CutOverlaps.History.Junction.Rotor
end
