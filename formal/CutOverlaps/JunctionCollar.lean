import CutOverlaps.JunctionTraces
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.Martingale.Convergence

/-! The remote future is asymptotically orthogonal to centered targets, uniformly in the test horizon. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open scoped RealInnerProductSpace
variable {A E : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
variable {p : Law A} {g : A → E ≃ₗᵢ[ℝ] E} {f : Target A E} {δ : ℝ}

theorem no_series [ProperSpace E] (tr : CommonStates.Readout.Trivial p.pair)
    (pos : AllLetters p) (hc : Centered p g f) (hd : 0 < δ) (D : Series p g f δ) : False := by
  obtain ⟨b,hb,hw,φ,_,lim⟩ := D.vector tr pos
  let F := fun j x => dist ((D (φ j)).last.get x) b
  have small : Tendsto (fun j => ∫ x, F j x ∂p.μ) atTop (𝓝 0) := by
    rw [←integral_zero (μ := p.μ) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 2)
      (fun j => (miss_int p (D (φ j)).last b).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro j
      filter_upwards with x
      unfold F
      rw [Real.norm_of_nonneg dist_nonneg,dist_eq_norm]
      linarith [norm_sub_le ((D (φ j)).last.get x) b,(D (φ j)).last.bound x]
    exact lim.mono fun x hx => tendsto_iff_dist_tendsto_zero.mp hx
  obtain ⟨j,hj⟩ := (small.eventually (gt_mem_nhds (half_pos hd))).exists
  have h := (D (φ j)).high.trans_le (score_control hc hw _ _)
  exact (not_lt.mpr h.le) (by unfold F at hj; linarith)

theorem low_score [ProperSpace E] (tr : CommonStates.Readout.Trivial p.pair)
    (pos : AllLetters p) (hc : Centered p g f) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ h, score p f (roll g n h) ≤ δ := by
  have exists_low : ∃ m, ∀ h, score p f (roll g m h) ≤ δ := by
    by_contra! many
    exact no_series tr pos hc hd (fun j => Classical.choice
      (spaced p g f (mul_pos (pow_pos (scale_pos j) 2) (scale_pos j)) many j))
  obtain ⟨m,hm⟩ := exists_low
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  intro h
  have e : (roll g (m+k) h).get = (roll g m (roll g k h)).get := funext (roll_add _ _ _ _)
  simpa only [score,e] using hm (roll g k h)

end Bridge
end CutOverlaps.History.Junction
end

/-! A finite-dimensional bridge theorem for arbitrary countable stationary alphabets. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open scoped RealInnerProductSpace
variable {A E : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
variable {p : Law A} {g : A → E ≃ₗᵢ[ℝ] E} {f : Target A E} {δ : ℝ}

def Test.scaleBy (h : Test A E) (c : ℝ) (hc : |c| ≤ 1) : Test A E where
  get x := c • h.get x
  width := h.width
  reads x y e := congrArg (c • ·) (h.reads x y e)
  bound x := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_one₀ hc (norm_nonneg _) (h.bound x)

def correlation (p : Law A) (f : Target A E) (h : Test A E) :=
  ∫ x, ⟪f.get x,h.get x⟫ ∂p.μ

theorem corr_int (p : Law A) (f : Target A E) (h : Test A E) :
    Integrable (fun x => ⟪f.get x,h.get x⟫) p.μ := by
  refine (integrable_const (1:ℝ)).mono'
    (f.meas.stronglyMeasurable.inner h.meas.stronglyMeasurable).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_one₀ (f.bound _) (norm_nonneg _) (h.bound _))

theorem by_score (c : ℝ) (hc : |c| ≤ 1) (n : ℕ) (h : Test A E) :
    (2*c) * correlation p f (roll g n h) - c^2 ≤ score p f (roll g n (h.scaleBy c hc)) := by
  have it := (corr_int p f (roll g n h)).const_mul (2*c)
  have b := integrable_const (μ := p.μ) (c^2)
  have e : (∫ _ : Path A, c^2 ∂p.μ) = c^2 := by simp
  unfold correlation
  conv_lhs => rhs; rw [←e]
  rw [←integral_const_mul,←integral_sub it b]
  apply integral_mono (it.sub b) (gain_int p f _)
  intro x
  change (2*c)*⟪_,_⟫ - c^2 ≤ gain _ _
  have eq : (roll g n (h.scaleBy c hc)).get x = c • (roll g n h).get x := by
    simp only [roll,Test.scaleBy,map_smul]
  rw [eq,gain,inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have le : ‖(roll g n h).get x‖^2 ≤ 1 := by
    nlinarith [(roll g n h).bound x,norm_nonneg ((roll g n h).get x)]
  linarith only [mul_le_of_le_one_right (sq_nonneg c) le]

theorem mixing [ProperSpace E] (tr : CommonStates.Readout.Trivial p.pair)
    (pos : AllLetters p) (hc : Centered p g f) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ h, |correlation p f (roll g n h)| ≤ δ := by
  let t := min δ 1
  have ht : 0 < t := lt_min hd one_pos
  have u : |t| ≤ 1 := by rw [abs_of_pos ht]; exact min_le_right _ _
  have v : |-t| ≤ 1 := (abs_neg _).le.trans u
  filter_upwards [low_score tr pos hc (pow_pos ht 2)] with n hn
  intro h
  have upper := (by_score (p := p) (g := g) (f := f) t u n h).trans (hn _)
  have lower := (by_score (p := p) (g := g) (f := f) (-t) v n h).trans (hn _)
  apply le_trans _ (show t ≤ δ from min_le_left _ _)
  apply abs_le.mpr
  constructor <;> apply le_of_mul_le_mul_left _ ht <;> linarith

end Bridge
end CutOverlaps.History.Junction
end

/-! Scalar prediction, uniformly over future finite windows. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {δ : ℝ}

def idAction (A : Type*) : A → ℝ ≃ₗᵢ[ℝ] ℝ := fun _ => LinearIsometryEquiv.refl ℝ ℝ

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] in
theorem trivial_product (x : Path A) (n : ℕ) (v : ℝ) : product (idAction A) x n v = v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [product_succ]; exact ih

omit [MeasurableSingletonClass A] [Countable A] in
theorem real_int (p : Law A) {w : Path A → ℝ} (mw : Measurable w)
    (hw : ∀ x, |w x| ≤ 1) : Integrable w p.μ :=
  (integrable_const (1:ℝ)).mono' mw.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hw x)

theorem r_inner (x y : ℝ) : inner ℝ x y = y * x := rfl

theorem scalar (tr : CommonStates.Readout.Trivial p.pair) (pos : AllLetters p)
    {w : Path A → ℝ} (mw : Measurable w) (hw : ∀ x, w x ∈ Icc (0:ℝ) 1)
    (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ h : Test A ℝ,
      |(∫ x, w x * h.get (shift n x) ∂p.μ) - (∫ x, w x ∂p.μ) * (∫ x, h.get x ∂p.μ)| ≤ δ := by
  let c := ∫ x, w x ∂p.μ
  have it := real_int p mw fun x => (abs_of_nonneg (hw x).1).le.trans (hw x).2
  have c0 : 0 ≤ c := integral_nonneg fun _ => (hw _).1
  have c1 : c ≤ 1 := by
    simpa using integral_mono it (integrable_const (1:ℝ)) (fun x => (hw x).2)
  let f : Target A ℝ := ⟨fun x => w x - c, mw.sub measurable_const,fun x => by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [(hw x).1,(hw x).2]⟩
  have hc : Centered p (idAction A) f := by
    intro b _
    simp only [f,r_inner]
    rw [integral_const_mul,integral_sub it (integrable_const c)]
    simp [c]
  filter_upwards [mixing tr pos hc hd] with n hn
  intro h
  have a := hn h
  simp only [correlation,roll,trivial_product,r_inner,f] at a
  have m := p.moves n
  have ms : Measurable fun x => h.get (shift n x) := h.meas.comp m.measurable
  have hs (x : Path A) : |h.get (shift n x)| ≤ 1 := h.bound _
  have yi := real_int p ms hs
  have wi : Integrable (fun x => w x * h.get (shift n x)) p.μ := by
    apply real_int p (mw.mul ms)
    intro x
    rw [abs_mul,abs_of_nonneg (hw x).1]
    exact mul_le_one₀ (hw _).2 (abs_nonneg _) (hs _)
  have same := integral_map m.measurable.aemeasurable
    (h.meas.aestronglyMeasurable (μ := p.μ.map (shift n)))
  rw [m.map_eq] at same
  rw [same,←integral_const_mul,←integral_sub wi (yi.const_mul _)]
  convert a using 2
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [c]
  ring

end Bridge
end CutOverlaps.History.Junction
end

/-! Approximation on the future half-line without any assumption on possible continuations. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open scoped symmDiff
variable {A : Type*} [MeasurableSpace A]

theorem approximate (p : Law A) {S : Set (Stream A)} (m : MeasurableSet S)
    {δ : ℝ} (pos : 0 < δ) :
    ∃ (T : Set (Path A)) (h : Test A ℝ), MeasurableSet T ∧ h.get = T.indicator (fun _ => 1)
      ∧ p.μ.real (T ∆ (future ⁻¹' S)) ≤ δ := by
  let pad := rightPad ∘ (future (A := A))
  have mp : Measurable pad := rightPad_m.comp future_m
  have cover : ∃ D : Set (Set (Path A)), D.Countable ∧
      D ⊆ measurableCylinders (fun _ : ℤ => A) ∧ p.μ.map pad (⋃₀ D)ᶜ = 0 := by
    refine ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr
      (univ_mem_measurableCylinders _),?_⟩
    simp
  obtain ⟨U,hU,small⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (cylinder_ring A) cover generateFrom_measurableCylinders.symm (future_m m)
      (ENNReal.ofReal_pos.mpr pos)
  obtain ⟨mu,n,win⟩ := cylinder_window hU
  let T := pad ⁻¹' U
  have rd : Reads (n.toNat+1) (T.indicator (fun _ => (1:ℝ))) := by
    intro x y e
    have eq : x ∈ T ↔ y ∈ T := by
      apply win (pad x) (pad y)
      intro j _ hj
      change future x j.toNat = future y j.toNat
      rw [future_at,future_at]
      exact e _ (by omega) (by omega)
    simp only [Set.indicator, eq]
  have norm : ∀ x, ‖T.indicator (fun _ => (1:ℝ)) x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ T <;> simp [hx]
  refine ⟨T,⟨_,_,rd,norm⟩,mp mu,rfl,?_⟩
  have he : pad ⁻¹' (U ∆ (future ⁻¹' S)) = T ∆ (future ⁻¹' S) := by
    have eq : future ∘ pad = future (A := A) := by
      ext x i
      simp [pad,rightPad]
    rw [preimage_symmDiff,←preimage_comp,eq]
  rw [Measure.map_apply mp (mu.symmDiff (future_m m)),he] at small
  exact (ENNReal.toReal_lt_of_lt_ofReal small).le

theorem indicator_gap {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {w : X → ℝ} (mw : Measurable w) (hw : ∀ x, |w x| ≤ 1)
    {S T : Set X} (ms : MeasurableSet S) (mt : MeasurableSet T) :
    |(∫ x, w x * S.indicator (fun _ => (1:ℝ)) x ∂μ) -
      (∫ x, w x * T.indicator (fun _ => (1:ℝ)) x ∂μ)| ≤ μ.real (S ∆ T) := by
  let v := fun U : Set X => fun x => w x * U.indicator (fun _ => (1:ℝ)) x
  have it (U : Set X) (hU : MeasurableSet U) : Integrable (v U) μ := by
    apply (integrable_const (1:ℝ)).mono'
      (mw.mul (measurable_const.indicator hU)).aestronglyMeasurable
    filter_upwards with x
    by_cases hx : x ∈ U <;> simp [hx,hw x]
  rw [←integral_sub (it S ms) (it T mt)]
  have h := ms.symmDiff mt
  have a : (∫ x, (S ∆ T).indicator (fun _ => (1:ℝ)) x ∂μ) = μ.real (S ∆ T) := by
    rw [integral_indicator h]
    simp
  rw [←a, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_const _).indicator h) ?_
  filter_upwards with x
  by_cases hx : x ∈ S <;> by_cases hy : x ∈ T <;>
    simp [Set.indicator,mem_symmDiff,hx,hy,hw x,v]

end Bridge
end CutOverlaps.History.Junction
end

/-! The remote event may depend on the entire future. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open scoped symmDiff
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {δ : ℝ}

def bit {X : Type*} (S : Set X) := S.indicator (fun _ => (1:ℝ))

theorem bit_m {X : Type*} [MeasurableSpace X] {S : Set X} (ms : MeasurableSet S) :
    Measurable (bit S) := measurable_const.indicator ms

theorem bit_range {X : Type*} (S : Set X) (x : X) : bit S x ∈ Icc (0:ℝ) 1 := by
  by_cases hx : x ∈ S <;> simp [bit,hx]

theorem bit_comp {X Y : Type*} (S : Set X) (f : Y → X) (x : Y) :
    bit S (f x) = bit (f ⁻¹' S) x := by
  simp only [bit,indicator,mem_preimage]

theorem scalar_event (tr : CommonStates.Readout.Trivial p.pair) (pos : AllLetters p)
    {w : Path A → ℝ} (mw : Measurable w) (hw : ∀ x, w x ∈ Icc (0:ℝ) 1)
    (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Set (Stream A), MeasurableSet S →
      |(∫ x, w x * bit S (future (shift n x)) ∂p.μ) -
        (∫ x, w x ∂p.μ) * (∫ x, bit S (future x) ∂p.μ)| ≤ δ := by
  have e : 0 < δ/3 := by linarith
  filter_upwards [scalar tr pos mw hw e] with n hn
  intro S ms
  let U := future ⁻¹' S
  have mu : MeasurableSet U := future_m ms
  obtain ⟨T,h,mt,eq,small⟩ := approximate p ms e
  have hr (x) : |w x| ≤ 1 := (abs_of_nonneg (hw x).1).le.trans (hw x).2
  have one := hn h
  have two := indicator_gap p.μ mw hr ((measurable_shift (n:ℤ)) mt)
    ((measurable_shift (n:ℤ)) mu)
  have three := indicator_gap p.μ (measurable_const (a := (1:ℝ))) (fun _ => by norm_num) mt mu
  have control : |∫ x, w x ∂p.μ| ≤ 1 := by
    rw [abs_of_nonneg (integral_nonneg fun _ => (hw _).1)]
    simpa using integral_mono (real_int p mw hr) (integrable_const (1:ℝ)) (fun x => (hw x).2)
  rw [←preimage_symmDiff,measureReal_def,
    (p.moves n).measure_preimage (mt.symmDiff mu).nullMeasurableSet] at two
  simp only [one_mul] at three
  have mul := (mul_le_of_le_one_left (abs_nonneg _) control).trans three
  rw [←abs_mul,mul_sub] at mul
  change p.μ.real (T ∆ U) ≤ _ at small
  change |(∫ x, w x * bit (shift n ⁻¹' T) x ∂p.μ) -
    (∫ x, w x * bit (shift n ⁻¹' U) x ∂p.μ)| ≤ p.μ.real (T ∆ U) at two
  change h.get = bit T at eq
  rw [eq] at one
  simp only [bit_comp T (shift n)] at one
  unfold U at *
  simp only [bit,Set.indicator,mem_preimage] at one mul two ⊢
  apply abs_le.mpr
  constructor <;> linarith only [small,(abs_le.mp one).1,(abs_le.mp one).2,(abs_le.mp two).1,(abs_le.mp two).2,
    (abs_le.mp mul).1,(abs_le.mp mul).2]

end Bridge
end CutOverlaps.History.Junction
end

/-! Center each row of a two-ends event using an independent future. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge

abbrev Ends (A : Type*) := Stream A × Stream A
variable {A : Type*} [MeasurableSpace A] (p : Law A)

def ends (n : ℕ) (x : Path A) : Ends A := (past x, future (shift n x))
def split (x : Path A × Path A) : Ends A := (past x.1, future x.2)

theorem ends_m (n : ℕ) : Measurable (ends (A := A) n) :=
  past_m.prodMk (future_m.comp (measurable_shift _))

theorem split_m : Measurable (split (A := A)) :=
  (past_m.comp measurable_fst).prodMk (future_m.comp measurable_snd)

omit [MeasurableSpace A] in
theorem splice_left (x y : Path A) : past (splice 0 (x,y)) = past x := by
  ext i
  change splice 0 (x,y) (-(i:ℤ)-1) = x (-(i:ℤ)-1)
  simp [splice,show - (i:ℤ) - 1 < 0 by omega]

omit [MeasurableSpace A] in
theorem splice_right (n : ℕ) (x y : Path A) :
    future (shift n (splice 0 (x,y))) = future (shift n y) := by
  ext i
  simp [shift,splice,show ¬ (i:ℤ)+n < 0 by omega]

def mean (S : Set (Ends A)) (a : Stream A) := ∫ y, bit S (a,future y) ∂p.μ
def err (S : Set (Ends A)) (n : ℕ) (x : Path A) := bit S (ends n x) - mean p S (past x)

theorem mean_m {S : Set (Ends A)} (ms : MeasurableSet S) : Measurable (mean p S) := by
  have m : Measurable fun z : Stream A × Path A => bit S (z.1,future z.2) :=
    (bit_m ms).comp (measurable_fst.prodMk (future_m.comp measurable_snd))
  exact m.stronglyMeasurable.integral_prod_right'.measurable

theorem err_m {S : Set (Ends A)} (ms : MeasurableSet S) (n : ℕ) : Measurable (err p S n) :=
  ((bit_m ms).comp (ends_m n)).sub ((mean_m p ms).comp past_m)

theorem unit_int {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {w : X → ℝ} (mw : Measurable w) (hw : ∀ x, |w x| ≤ 1) : Integrable w μ :=
  (integrable_const (1:ℝ)).mono' mw.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hw x)

theorem bit_abs {X : Type*} (S : Set X) (x : X) : |bit S x| ≤ 1 :=
  (abs_of_nonneg (bit_range S x).1).le.trans (bit_range S x).2

theorem mean_range {S : Set (Ends A)} (ms : MeasurableSet S) (a : Stream A) :
    mean p S a ∈ Icc (0:ℝ) 1 := by
  have it : Integrable (fun y => bit S (a,future y)) p.μ :=
    unit_int ((bit_m ms).comp (measurable_const.prodMk future_m)) fun y => bit_abs _ _
  refine ⟨integral_nonneg fun _ => (bit_range _ _).1,?_⟩
  simpa [mean] using integral_mono it (integrable_const (1:ℝ))
    (fun _ => (bit_range _ _).2)

theorem err_bound {S : Set (Ends A)} (ms : MeasurableSet S) (n : ℕ) (x : Path A) :
    |err p S n x| ≤ 1 := by
  have a := bit_range S (ends n x)
  have b := mean_range p ms (past x)
  unfold err
  exact abs_le.mpr ⟨by linarith [a.1,b.2],by linarith [a.2,b.1]⟩

end Bridge
end CutOverlaps.History.Junction
end

/-! Integrate the rowwise error under the independent law. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {δ : ℝ}

theorem integrate_rows {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : ℕ → X × Y → ℝ) (mf : ∀ n, Measurable (F n)) (hf : ∀ n z, |F n z| ≤ 1)
    (lim : ∀ x, Tendsto (fun n => ∫ y, F n (x,y) ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, F n z ∂μ.prod ν) atTop (𝓝 0) := by
  have it (n : ℕ) : Integrable (F n) (μ.prod ν) := unit_int (mf n) (hf n)
  simp_rw [fun n => integral_prod (F n) (it n)]
  rw [←integral_zero (μ := μ) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (mf n).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    (integrable_const _) ?_ (Eventually.of_forall lim)
  intro n
  filter_upwards with x
  have l := norm_integral_le_of_norm_le (integrable_const (μ := ν) (1:ℝ))
    (f := fun y => F n (x,y)) (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact hf n _)
  simpa using l

theorem row (tr : CommonStates.Readout.Trivial p.pair) (pos : AllLetters p)
    (S : ℕ → Set (Ends A)) (ms : ∀ n, MeasurableSet (S n)) (x : Path A)
    (w : Path A → ℝ) (mw : Measurable w) (hw : ∀ y, w y ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => ∫ y, w y * err p (S n) n (splice 0 (x,y)) ∂p.μ) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [scalar_event tr pos mw hw (half_pos hε)] with n hn
  let a := past x
  let Q := fun y : Stream A => (a,y)
  let u := Q ⁻¹' S n
  have mq : Measurable Q := measurable_const.prodMk measurable_id
  have h := hn u (mq (ms n))
  let c := ∫ y, bit u (future y) ∂p.μ
  have it := real_int p mw fun y => (abs_of_nonneg (hw y).1).le.trans (hw y).2
  have a1 : Integrable (fun y => w y * bit u (future (shift n y))) p.μ := by
    refine real_int p (mw.mul ((bit_m (mq (ms n))).comp (future_m.comp (measurable_shift _)))) ?_
    intro y
    rw [abs_mul,abs_of_nonneg (hw _).1]
    exact mul_le_one₀ (hw _).2 (abs_nonneg _) (bit_abs _ _)
  have eq (y : Path A) : err p (S n) n (splice 0 (x,y)) = bit u (future (shift n y)) - c := by
    simp only [err,ends,splice_left,splice_right,mean,u,c,bit,indicator,mem_preimage,Q,a]
  rw [dist_zero_right,Real.norm_eq_abs]
  simp_rw [eq,mul_sub]
  rw [integral_sub a1 (it.mul_const c),integral_mul_const]
  exact h.trans_lt (half_lt_self hε)

end Bridge
end CutOverlaps.History.Junction
end

/-! Uniform comparison on both infinite half-lines with the product of their true marginals. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {δ : ℝ}

theorem err_limit (tr : CommonStates.Readout.Trivial p.pair) (pos : AllLetters p)
    (S : ℕ → Set (Ends A)) (ms : ∀ n, MeasurableSet (S n)) :
    Tendsto (fun n => ∫ z, err p (S n) n z ∂p.μ) atTop (𝓝 0) := by
  refine lift_weak p.ac (F := fun n => err p (S n) n)
    (fun n => err_m _ (ms n) _) (fun n => err_bound _ (ms n) _) ?_
  intro w mw hw
  let H := fun n z => w z * err p (S n) n z
  have mh (n) : Measurable (H n) := mw.mul (err_m _ (ms _) _)
  have hh (n z) : |H n z| ≤ 1 := by
    unfold H
    rw [abs_mul,abs_of_nonneg (hw _).1]
    exact mul_le_one₀ (hw _).2 (abs_nonneg _) (err_bound _ (ms _) _ _)
  have eq (n) : (∫ z, H n z ∂joint p.μ 0) = ∫ z, H n (splice 0 z) ∂p.μ.prod p.μ :=
    integral_map (measurable_splice _).aemeasurable (mh n).aestronglyMeasurable
  change Tendsto (fun n => ∫ z, H n z ∂joint p.μ 0) _ _
  simp_rw [eq]
  refine integrate_rows p.μ p.μ (fun n => H n ∘ splice 0)
    (fun n => (mh n).comp (measurable_splice _)) (fun n z => hh n _) ?_
  intro x
  exact row tr pos S ms x (fun y => w (splice 0 (x,y)))
    (mw.comp ((measurable_splice _).comp (measurable_const.prodMk measurable_id))) (fun _ => hw _)

omit [MeasurableSingletonClass A] [Countable A] in
theorem err_formula (p : Law A) {S : Set (Ends A)} (ms : MeasurableSet S) (n : ℕ) :
    (∫ z, err p S n z ∂p.μ) =
      p.μ.real (ends n ⁻¹' S) - (p.μ.prod p.μ).real (split ⁻¹' S) := by
  have a : Integrable (fun z => bit S (ends n z)) p.μ :=
    unit_int ((bit_m ms).comp (ends_m _)) (fun _ => bit_abs _ _)
  have b : Integrable (fun z => bit S (split z)) (p.μ.prod p.μ) :=
    unit_int ((bit_m ms).comp split_m) (fun _ => bit_abs _ _)
  have c : Integrable (fun z => mean p S (past z)) p.μ :=
    unit_int ((mean_m p ms).comp past_m) (fun _ => (abs_of_nonneg
      (mean_range _ ms _).1).le.trans (mean_range _ ms _).2)
  have eq : (∫ z, mean p S (past z) ∂p.μ) =
      (∫ z, bit S (split z) ∂p.μ.prod p.μ) := (integral_prod _ b).symm
  unfold err
  rw [integral_sub a c,eq]
  simp only [bit_comp S (ends n), bit_comp S split]
  unfold bit
  rw [integral_indicator (ends_m _ ms),integral_indicator (split_m ms)]
  simp

theorem beta (tr : CommonStates.Readout.Trivial p.pair) (pos : AllLetters p) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Set (Ends A), MeasurableSet S →
      |p.μ.real (ends n ⁻¹' S) - (p.μ.prod p.μ).real (split ⁻¹' S)| ≤ δ := by
  let P := fun n (S : Set (Ends A)) =>
    δ < |p.μ.real (ends n ⁻¹' S) - (p.μ.prod p.μ).real (split ⁻¹' S)|
  have pick (n) : ∃ S, MeasurableSet S ∧ ((∃ D, MeasurableSet D ∧ P n D) → P n S) := by
    by_cases h : ∃ D, MeasurableSet D ∧ P n D
    · obtain ⟨D,m,d⟩ := h
      exact ⟨D,m,fun _ => d⟩
    exact ⟨∅,MeasurableSet.empty,fun a => (h a).elim⟩
  choose S ms high using pick
  filter_upwards [((err_limit tr pos S ms).abs.eventually
    (gt_mem_nhds (show |(0:ℝ)| < δ by simpa)))] with n hn
  intro D md
  rw [err_formula p (ms n) n] at hn
  exact le_of_not_gt fun h => hn.not_ge (high n ⟨D,md,h⟩).le

end Bridge
end CutOverlaps.History.Junction
end

/-! Two finite strings determine the local observation at a cut. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {r s : ℕ}

def collar (r : ℕ) (x : Path A) : Word A r × Word A r :=
  (block 0 r (shift (-(r:ℤ)) x), block 0 r x)

def nest (h : r ≤ s) (w : Word A s × Word A s) : Word A r × Word A r :=
  (fun j => w.1 ⟨j.val+(s-r),by omega⟩, fun j => w.2 ⟨j.val,by omega⟩)

omit [MeasurableSingletonClass A] [Countable A] in
theorem collar_m (r : ℕ) : Measurable (collar (A := A) r) :=
  ((measurable_block _ _).comp (measurable_shift _)).prodMk (measurable_block _ _)

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] in
theorem collar_nest (h : r ≤ s) (x : Path A) : nest h (collar s x) = collar r x := by
  refine Prod.ext (funext fun j => ?_) rfl
  simp only [collar,nest,block,shift]
  congr 1
  omega

def collars (A : Type*) [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] :
    Filtration ℕ (inferInstance : MeasurableSpace (Path A)) where
  seq n := MeasurableSpace.comap (collar n) inferInstance
  mono' := by
    rintro n m h _ ⟨U,mU,rfl⟩
    refine ⟨nest h ⁻¹' U,Set.Countable.measurableSet (to_countable _),?_⟩
    ext x
    simp only [mem_preimage,collar_nest]
  le' := fun n _ h => by
    obtain ⟨U,mU,rfl⟩ := h
    exact collar_m _ mU

theorem collars_full :
    (⨆ n, collars A n) = (inferInstance : MeasurableSpace (Path A)) := by
  refine le_antisymm (iSup_le (collars A).le) ?_
  change (MeasurableSpace.pi : MeasurableSpace (ℤ → A)) ≤ _
  conv => lhs; rw [MeasurableSpace.pi_eq_generateFrom_projections]
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨i,S,mS,rfl⟩
  let r := i.natAbs+1
  apply le_iSup (fun n => collars A n) r
  by_cases p : 0 ≤ i
  · let j : Fin r := ⟨i.toNat,by unfold r;omega⟩
    refine ⟨{w | w.2 j ∈ S},Set.Countable.measurableSet (to_countable _),?_⟩
    ext x
    simp [collar,block,j,Int.toNat_of_nonneg p]
  let j : Fin r := ⟨(i+(r:ℤ)).toNat,by unfold r;omega⟩
  refine ⟨{w | w.1 j ∈ S},Set.Countable.measurableSet (to_countable _),?_⟩
  ext x
  have e : (j.val:ℤ) + -(r:ℤ) = i := by unfold j r; dsimp; omega
  simp [collar,block,shift,e]

end Bridge
end CutOverlaps.History.Junction
end

/-! Density predictions on finite windows converge in mean. Every prediction integrates correctly over every observed event. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {r s : ℕ}

open scoped ProbabilityTheory

omit [MeasurableSingletonClass A] [Countable A] in
theorem rn_integrable (P Q : Measure (Path A)) [IsFiniteMeasure P] :
    Integrable (fun x => (P.rnDeriv Q x).toReal) Q :=
  integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ _))

theorem predict (p : Law A) {ε : ℝ} (pe : 0 < ε) :
    let Q := joint p.μ 0
    let f := fun x => (p.μ.rnDeriv Q x).toReal
    ∀ᶠ r in atTop, ∃ g : Word A r × Word A r → ℝ, (∀ z, 0 ≤ g z) ∧
      Integrable (g ∘ collar r) Q ∧
      (∫ x, |g (collar r x) - f x| ∂Q) ≤ ε ∧
      ∀ S : Set (Path A), MeasurableSet[collars A r] S →
        (∫ x in S, g (collar r x) ∂Q) = p.μ.real S := by
  intro Q f
  have it : Integrable f Q := rn_integrable _ _
  have me : StronglyMeasurable[⨆ n, collars A n] f := by
    rw [collars_full]
    exact (p.μ.measurable_rnDeriv Q).ennreal_toReal.stronglyMeasurable
  have lim := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp
    (it.tendsto_eLpNorm_condExp (ℱ := collars A) me)
  rw [ENNReal.toReal_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds pe)] with r low
  let u := Q[f | collars A r]
  have sm : StronglyMeasurable[(inferInstance : MeasurableSpace
      (Word A r × Word A r)).comap (collar r)] u := stronglyMeasurable_condExp
  obtain ⟨h,_,eq⟩ := sm.exists_eq_measurable_comp
  let g := fun z => max (h z) 0
  have nn : 0 ≤ᶠ[ae Q] u := condExp_nonneg (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  have ae : u =ᵐ[Q] g ∘ collar r := by
    filter_upwards [nn] with x hx
    change 0 ≤ u x at hx
    rw [eq] at hx ⊢
    exact (max_eq_left hx).symm
  have iu : Integrable u Q := integrable_condExp
  refine ⟨g,fun z => le_max_right _ _,iu.congr ae,?_,fun S ms => ?_⟩
  · change (eLpNorm (u - f) 1 Q).toReal < ε at low
    rw [eLpNorm_one_eq_lintegral_enorm,
      ← integral_norm_eq_lintegral_enorm (iu.sub it).aestronglyMeasurable] at low
    refine le_trans (le_of_eq (integral_congr_ae ?_)) low.le
    filter_upwards [ae] with x he
    simp only [Real.norm_eq_abs,Pi.sub_apply,he,Function.comp_apply]
  · have same : (∫ x in S, g (collar r x) ∂Q) = ∫ x in S, u x ∂Q :=
      integral_congr_ae (ae_restrict_of_ae ae.symm)
    exact same.trans ((setIntegral_condExp ((collars A).le r) it ms).trans
      (Measure.setIntegral_toReal_rnDeriv p.ac S))

end Bridge
end CutOverlaps.History.Junction
end

/-! Normalization at every right word of positive mass. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {r s : ℕ}

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] in
theorem collar_splice (x y : Path A) :
    collar r (splice 0 (x,y)) = ((collar r x).1,(collar r y).2) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · simp [collar,block,shift,splice,show (j.val : ℤ) + - (r:ℤ) < 0 by omega]
  simp [collar,block,splice]

theorem right_window (v : Word A r) :
    MeasurableSet[collars A r] {x | block 0 r x = v} :=
  ⟨{w | w.2 = v},Set.Countable.measurableSet (to_countable _),rfl⟩

theorem slice_formula (p : Law A) (v : Word A r) (g : Word A r × Word A r → ℝ) :
    let S := {x | block 0 r x = v}
    (∫ x in S, g (collar r x) ∂joint p.μ 0) =
      (∫ x, g ((collar r x).1,v) ∂p.μ) * p.μ.real S := by
  intro S
  have ms : MeasurableSet S := (collars A).le r _ (right_window v)
  have mg : Measurable g := measurable_of_countable _
  have a := (mg.comp (collar_m r)).indicator ms
  rw [← integral_indicator ms]
  change (∫ x, S.indicator (g ∘ collar r) x ∂(p.μ.prod p.μ).map (splice 0)) = _
  rw [integral_map (measurable_splice 0).aemeasurable a.aestronglyMeasurable]
  let Y := S.indicator fun _ => (1:ℝ)
  have iy : (∫ x, Y x ∂p.μ) = p.μ.real S := by
    simp [Y,integral_indicator ms]
  rw [←iy,← integral_prod_mul]
  refine integral_congr_ae (Eventually.of_forall ?_)
  rintro ⟨x,y⟩
  have eq : splice 0 (x,y) ∈ S ↔ y ∈ S :=
    (congrArg (fun z : Word A r × Word A r => z.2 = v)
      (collar_splice x y)).to_iff
  by_cases hy : y ∈ S
  · have e : (collar r y).2 = v := hy
    simp only [Function.comp_apply,indicator_of_mem (eq.mpr hy),collar_splice,e,Y,
      indicator_of_mem hy,mul_one]
  simp only [indicator_of_notMem (mt eq.mp hy),Y,indicator_of_notMem hy,mul_zero]

theorem right_mass (p : Law A) (v : Word A r) :
    (joint p.μ 0).real {x | block 0 r x = v} = p.μ.real {x | block 0 r x = v} := by
  simpa using slice_formula p v (fun _ => 1)

end Bridge
end CutOverlaps.History.Junction
end
