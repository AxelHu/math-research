import CutOverlaps.JunctionCollar
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Give null right strings the constant row. This keeps the integral of each row equal to one without requiring any cylinder to be positive. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {r s : ℕ}

theorem rows_ae (p : Law A) (r : ℕ) :
    ∀ᵐ x ∂joint p.μ 0, p.μ.real {y | block 0 r y = block 0 r x} ≠ 0 := by
  have aux : ∀ v : Word A r, ∀ᵐ x ∂joint p.μ 0,
      block 0 r x = v → p.μ.real {y | block 0 r y = v} ≠ 0 := by
    intro v
    by_cases e : p.μ.real {y | block 0 r y = v} = 0
    · have eq := (right_mass p v).trans e
      have z := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp eq
      have no : ∀ᵐ x ∂joint p.μ 0, block 0 r x ≠ v := by
        rw [ae_iff]
        simpa using z
      exact no.mono fun _ h he => (h he).elim
    exact Eventually.of_forall fun _ _ => e
  filter_upwards [ae_all_iff.mpr aux] with x hx
  exact hx _ rfl

theorem normalized (p : Law A) {ε : ℝ} (pe : 0 < ε) :
    let Q := joint p.μ 0
    let f := fun x => (p.μ.rnDeriv Q x).toReal
    ∀ᶠ r in atTop, ∃ h : Word A r → Word A r → ℝ, (∀ u v, 0 ≤ h u v) ∧
      (∀ v, (∫ x, h ((collar r x).1) v ∂p.μ) = 1) ∧
      Integrable (fun x => h (collar r x).1 (collar r x).2) Q ∧
      (∫ x, |h (collar r x).1 (collar r x).2 - f x| ∂Q) ≤ ε := by
  intro Q f
  filter_upwards [predict p pe] with r h
  obtain ⟨g,nn,it,close,accurate⟩ := h
  let S := fun v : Word A r => {x | block 0 r x = v}
  let h := fun u v => if p.μ.real (S v) = 0 then (1:ℝ) else g (u,v)
  have ae : g ∘ collar r =ᵐ[Q] fun x => h (collar r x).1 (collar r x).2 := by
    filter_upwards [rows_ae p r] with x hx
    exact (if_neg hx).symm
  refine ⟨h,fun u v => ?_,fun v => ?_,it.congr ae,?_⟩
  · unfold h
    split
    · exact zero_le_one
    exact nn _
  · by_cases hv : p.μ.real (S v) = 0
    · simp [h,hv]
    simp only [h,if_neg hv]
    apply mul_right_cancel₀ hv
    rw [one_mul]
    exact (slice_formula p v g).symm.trans (accurate (S v) (right_window v))
  refine le_trans (le_of_eq (integral_congr_ae ?_)) close
  filter_upwards [ae] with x hx
  rw [←hx]
  rfl

end Bridge
end CutOverlaps.History.Junction
end

/-! Local density at a reverse cut. The same nonnegative row-normalized matrix works for all measurable tests, including those using both infinite half-lines. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {r s : ℕ}

theorem local_density (p : Law A) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∃ h : Word A r → Word A r → ℝ, (∀ u v, 0 ≤ h u v) ∧
      (∀ v, (∫ x, h (block 0 r (shift (-(r:ℤ)) x)) v ∂p.μ) = 1) ∧
      ∀ F : Path A → ℝ, Measurable F → (∀ x, F x ∈ Icc (0:ℝ) 1) →
        |(∫ x, F x ∂p.μ) - (∫ x, h (block 0 r (shift (-(r:ℤ)) x)) (block 0 r x) *
          F x ∂joint p.μ 0)| ≤ ε := by
  filter_upwards [normalized p pe] with r hr
  obtain ⟨h,nn,rows,it,close⟩ := hr
  refine ⟨h,nn,rows,fun F mf hb => ?_⟩
  let Q := joint p.μ 0
  let f := fun x => (p.μ.rnDeriv Q x).toReal
  let g := fun x => h (collar r x).1 (collar r x).2
  have aux {w : Path A → ℝ} (hw : Integrable w Q) :
      Integrable (fun x => w x * F x) Q := by
    refine hw.norm.mono' (hw.aestronglyMeasurable.mul mf.aestronglyMeasurable) ?_
    refine Eventually.of_forall fun x => ?_
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hb x).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb x).2
  have fr : Integrable f Q := rn_integrable _ _
  change |(∫ x, F x ∂p.μ) - (∫ x, g x * F x ∂Q)| ≤ ε
  rw [← integral_toReal_rnDeriv_mul p.ac,← integral_sub (aux fr) (aux it),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((it.sub fr).abs) ?_).trans close
  refine Eventually.of_forall fun x => ?_
  change ‖f x * F x - g x * F x‖ ≤ |g x - f x|
  rw [←sub_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hb x).1,abs_sub_comm]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb x).2

end Bridge
end CutOverlaps.History.Junction
end

/-! The deterministic subspace is invariant in both directions. It removes the only obstruction to factorization at the ends of a long word. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open scoped RealInnerProductSpace
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : A → E ≃ₗᵢ[ℝ] E} {u v b : E} {m n r : ℕ}

def still (g : A → E ≃ₗᵢ[ℝ] E) : Submodule ℝ E where
  carrier := {v | Blind g v}
  zero_mem' i := ⟨0,fun _ => map_zero _⟩
  add_mem' := by
    intro a b ha hb i
    obtain ⟨c,hc⟩ := ha i
    obtain ⟨d,hd⟩ := hb i
    exact ⟨c+d,fun x => by rw [map_add,hc,hd]⟩
  smul_mem' := by
    intro a b hb i
    obtain ⟨c,hc⟩ := hb i
    exact ⟨a • c,fun x => by rw [map_smul,hc]⟩

theorem Blind.forward (hb : Blind g b) (x : Path A) (n : ℕ) :
    Blind g (product g x n b) := by
  obtain ⟨w,hw⟩ := hb n
  rw [hw]
  exact hb.moves n hw

variable [FiniteDimensional ℝ E]

theorem Blind.preimage (hb : Blind g b) (x : Path A) (n : ℕ) :
    ∃ c : E, Blind g c ∧ ∀ y, product g y n c = b := by
  let U := product g x n
  let L : still g →ₗ[ℝ] still g :=
    U.toLinearEquiv.toLinearMap.restrict (fun _ h => Blind.forward h x n)
  have inj : Function.Injective L := by
    intro a d ha
    exact Subtype.ext (U.injective (congrArg Subtype.val ha))
  obtain ⟨c,hc⟩ := LinearMap.surjective_of_injective inj ⟨b,hb⟩
  have eq : product g x n c.val = b := congrArg Subtype.val hc
  obtain ⟨w,hw⟩ := (show Blind g c.val from c.property) n
  exact ⟨c.val,c.property,fun y => (hw y).trans ((hw x).symm.trans eq)⟩

theorem Blind.coefficient (hb : Blind g b) (x y : Path A) (n : ℕ) (v : E) :
    ⟪b,product g x n v⟫ = ⟪b,product g y n v⟫ := by
  obtain ⟨c,_,hc⟩ := hb.preimage x n
  calc
    _ = ⟪c,v⟫ := by rw [←hc x,LinearIsometryEquiv.inner_map_map]
    _ = _ := by rw [←hc y,LinearIsometryEquiv.inner_map_map]

theorem decompose (g : A → E ≃ₗᵢ[ℝ] E) (u : E) :
    ∃ b, Blind g b ∧ ∀ c, Blind g c → ⟪u,c⟫ = ⟪b,c⟫ := by
  refine ⟨(still g).starProjection u,(still g).starProjection_apply_mem _,fun c hc => ?_⟩
  have e := (Submodule.mem_orthogonal (still g) _).mp
    (Submodule.sub_starProjection_mem_orthogonal (K := still g) u) c hc
  rwa [real_inner_comm,inner_sub_left,sub_eq_zero] at e

end Bridge
end CutOverlaps.History.Junction
end

/-! The exterior at an internal word is represented as a single path, with the right end translated back to the cut. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {r n m : ℕ} {p : Law A}

def exterior (n : ℕ) (x : Path A) := splice 0 (x,shift (n:ℤ) x)

def mass (p : Law A) {n : ℕ} (v : Word A n) :=
  p.μ.real {x | block 0 n x = v}

def outside (p : Law A) {n : ℕ} (v : Word A n) (H : Set (Path A)) :=
  p.μ.real ({x | block 0 n x = v} ∩ (exterior n ⁻¹' H)) / mass p v

omit [MeasurableSingletonClass A] [Countable A] in
theorem exterior_m (n : ℕ) : Measurable (exterior (A := A) n) :=
  (measurable_splice _).comp (measurable_id.prodMk (measurable_shift _))

omit [Countable A] in
theorem letters_m (v : Word A n) : MeasurableSet {x | block 0 n x = v} :=
  (measurable_block 0 n) (measurableSet_singleton v)

omit [MeasurableSingletonClass A] [Countable A] in
theorem mass_nn (p : Law A) (v : Word A n) : 0 ≤ mass p v := measureReal_nonneg

omit [MeasurableSingletonClass A] [Countable A] in
theorem outside_range (p : Law A) (v : Word A n) (H : Set (Path A)) :
    outside p v H ∈ Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg measureReal_nonneg (mass_nn _ _),?_⟩
  rcases (mass_nn p v).eq_or_lt with z|pos
  · simp [outside,←z]
  exact (div_le_one pos).mpr (measureReal_mono inter_subset_left)

omit [MeasurableSingletonClass A] [Countable A] in
theorem mass_mul_outside (p : Law A) (v : Word A n) (H : Set (Path A)) :
    mass p v * outside p v H =
      p.μ.real ({x | block 0 n x = v} ∩ (exterior n ⁻¹' H)) := by
  unfold outside
  rcases (mass_nn p v).eq_or_lt with z|pos
  · rw [←z,zero_mul]
    exact le_antisymm measureReal_nonneg ((measureReal_mono inter_subset_left).trans z.ge)
  exact mul_div_cancel₀ _ pos.ne'

end Bridge
end CutOverlaps.History.Junction
end

/-! Remove the unit ball convention for a pair of fixed tests. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open scoped RealInnerProductSpace
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : A → E ≃ₗᵢ[ℝ] E} {u v b : E} {m n r : ℕ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A}

theorem finite_mixing (tr : CommonStates.Readout.Trivial p.pair) (pos : AllLetters p)
    {f h : Path A → E} (mf : Measurable f)
    (center : ∀ b, Blind g b → (∫ x, ⟪f x,b⟫ ∂p.μ) = 0)
    (rd : Reads r h) {C : ℝ} (pc : 0 < C) (cf : ∀ x, ‖f x‖ ≤ C) (ch : ∀ x, ‖h x‖ ≤ C) :
    Tendsto (fun n : ℕ => ∫ x, ⟪f x, product g x n (h (shift n x))⟫ ∂p.μ)
      atTop (𝓝 0) := by
  have one (z : E) (hz : ‖z‖ ≤ C) : ‖C⁻¹ • z‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr pc).le,inv_mul_le_iff₀ pc,mul_one]
    exact hz
  let a : Target A E := ⟨fun x => C⁻¹ • f x,measurable_const.smul mf,
    fun x => one _ (cf x)⟩
  let b : Test A E := ⟨fun x => C⁻¹ • h x,r,
    fun x y e => congrArg (C⁻¹ • ·) (rd x y e),fun x => one _ (ch x)⟩
  have centered : Centered p g a := by
    intro z hz
    simp only [a,real_inner_smul_left,integral_const_mul,center z hz,mul_zero]
  have t : Tendsto (fun n => correlation p a (roll g n b)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hd => ?_
    filter_upwards [mixing tr pos centered (half_pos hd)] with n hn
    rw [dist_zero_right,Real.norm_eq_abs]
    exact lt_of_le_of_lt (hn b) (half_lt_self hd)
  have l := t.const_mul (C*C)
  rw [mul_zero] at l
  refine l.congr' (Eventually.of_forall fun n => ?_)
  simp only [correlation,a,roll,b,map_smul,real_inner_smul_left,real_inner_smul_right,
    integral_const_mul]
  field_simp

end Bridge
end CutOverlaps.History.Junction
end

/-! Cut the finite-window density off from above. The resulting rows can lose mass but never gain it. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {r n m : ℕ} {p : Law A}

variable {ε : ℝ}

theorem clip_small {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f : X → ℝ} (it : Integrable f ν) (nn : ∀ x, 0 ≤ f x) (pe : 0 < ε) :
    ∃ M : ℝ, 1 ≤ M ∧ (∫ x, |min (f x) M - f x| ∂ν) ≤ ε := by
  let a := fun (k : ℕ) x => |min (f x) (k:ℝ) - f x|
  have h : Tendsto (fun k => ∫ x, a k x ∂ν) atTop (𝓝 0) := by
    rw [← integral_zero (μ := ν) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence f
      (fun k => continuous_abs.comp_aestronglyMeasurable
        ((it.aestronglyMeasurable.inf (aestronglyMeasurable_const (b := (k:ℝ)))).sub
          it.aestronglyMeasurable)) it ?_ ?_
    · intro k
      filter_upwards with x
      have low := le_min (nn x) (Nat.cast_nonneg (α := ℝ) k)
      unfold a
      rw [Real.norm_eq_abs,abs_abs,abs_of_nonpos (sub_nonpos.mpr (min_le_left _ _))]
      linarith
    filter_upwards with x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x))] with k hk
    simp [a,min_eq_left hk]
  obtain ⟨k,big,small⟩ := ((eventually_ge_atTop 1).and (h.eventually (gt_mem_nhds pe))).exists
  exact ⟨k,by exact_mod_cast big,small.le⟩

structure Seam (p : Law A) (r : ℕ) (ε : ℝ) where
  h : Word A r → Word A r → ℝ
  M : ℝ
  big : 1 ≤ M
  nn : ∀ a b, 0 ≤ h a b
  high : ∀ a b, h a b ≤ M
  row : ∀ b, (∫ x, h (collar r x).1 b ∂p.μ) ≤ 1
  error : (∫ x, |h (collar r x).1 (collar r x).2 -
    (p.μ.rnDeriv (joint p.μ 0) x).toReal| ∂joint p.μ 0) ≤ ε

theorem seams (p : Law A) (pe : 0 < ε) :
    ∀ᶠ r in atTop, Nonempty (Seam p r ε) := by
  filter_upwards [normalized p (half_pos pe)] with r hr
  obtain ⟨h,nn,rows,it,small⟩ := hr
  obtain ⟨M,big,low⟩ := clip_small it (fun x => nn _ _) (half_pos pe)
  have mp := zero_le_one.trans big
  let Q := joint p.μ 0
  let f := fun x => (p.μ.rnDeriv Q x).toReal
  let g := fun x => h (collar r x).1 (collar r x).2
  refine ⟨fun a b => min (h a b) M,M,big,fun a b => le_min (nn a b) mp,
    fun a b => min_le_right _ _,fun b => ?_,?_⟩
  · have ir : Integrable (fun x => h (collar r x).1 b) p.μ :=
      Integrable.of_integral_ne_zero (by rw [rows];norm_num)
    exact (integral_mono (ir.inf (integrable_const M)) ir fun _ => min_le_left _ _).trans_eq
      (rows b)
  have ig : Integrable (fun x => min (g x) M) Q := it.inf (integrable_const M)
  have i1 := (ig.sub it).abs
  have i2 := (it.sub (rn_integrable p.μ Q)).abs
  exact (integral_mono (ig.sub (rn_integrable p.μ Q)).abs (i1.add i2)
    (fun x => abs_sub_le _ (g x) (f x))).trans
      ((integral_add i1 i2).le.trans ((add_le_add low small).trans_eq (add_halves ε)))

end Bridge
end CutOverlaps.History.Junction
end

/-! Prescribe a left event and a finite observation ending exactly at the right endpoint of a product. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open scoped RealInnerProductSpace
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : A → E ≃ₗᵢ[ℝ] E} {u v b : E} {m n r : ℕ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A}

variable {S T : Set (Path A)}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem on_vectors (g : A → E ≃ₗᵢ[ℝ] E) (n : ℕ) (v : E) :
    Measurable (fun x => product g x n v) :=
  Reads.meas (n := n) (fun x y eq => congrArg (fun U : E ≃ₗᵢ[ℝ] E => U v)
    (product_reads g n x y eq))

theorem weighted_int (p : Law A) (g : A → E ≃ₗᵢ[ℝ] E) (u v : E)
    (ms : MeasurableSet S) (mt : MeasurableSet T) (n r : ℕ) :
    Integrable (fun x => bit S x * bit T (shift n x) * ⟪u,product g x (n+r) v⟫) p.μ := by
  refine (integrable_const (‖u‖*‖v‖)).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact (((bit_m ms).mul ((bit_m mt).comp (measurable_shift _))).mul
      (stronglyMeasurable_const.inner (on_vectors g (n+r) v).stronglyMeasurable).measurable).aestronglyMeasurable
  rw [Real.norm_eq_abs,abs_mul,abs_mul]
  have b := mul_le_one₀ (bit_abs S x) (abs_nonneg _) (bit_abs T (shift n x))
  exact (mul_le_of_le_one_left (abs_nonneg _) b).trans
    ((abs_real_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map]))

omit [MeasurableSingletonClass A] [Countable A] in
theorem bit_mass (p : Law A) (ms : MeasurableSet S) : (∫ x, bit S x ∂p.μ) = p.μ.real S :=
  by simp [bit,integral_indicator ms]

omit [MeasurableSingletonClass A] [Countable A] in
theorem shifted_mass (p : Law A) (mt : MeasurableSet T) (n : ℕ) :
    (∫ x, bit T (shift n x) ∂p.μ) = p.μ.real T := by
  have e := integral_map (measurable_shift (n:ℤ)).aemeasurable
    (μ := p.μ) (bit_m mt).aestronglyMeasurable
  rw [(p.moves n).map_eq,bit_mass p mt] at e
  exact e.symm

omit [FiniteDimensional ℝ E] [MeasurableSingletonClass A] [Countable A]
    [MeasurableSpace E] [BorelSpace E] in
theorem prefix_center (p : Law A) (ms : MeasurableSet S)
    (b u z : E) (eq : ⟪u,z⟫ = ⟪b,z⟫) :
    (∫ x, ⟪bit S x • u - p.μ.real S • b,z⟫ ∂p.μ) = 0 := by
  simp only [inner_sub_left,real_inner_smul_left,eq]
  rw [integral_sub ((real_int p (bit_m ms) (bit_abs _)).mul_const _)
    (integrable_const _), integral_mul_const,bit_mass p ms,integral_const]
  simp

end Bridge
end CutOverlaps.History.Junction
end

/-! One-cut comparison in iterated-integral form. The next cut will be made on the true right marginal. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {r n m : ℕ} {p : Law A}

variable {ε : ℝ}
namespace Seam
variable (s : Seam p r ε)

omit [Countable A] [MeasurableSingletonClass A] in
theorem bound_int {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} {C : ℝ} (mf : Measurable f) (low : ∀ x, 0 ≤ f x) (high : ∀ x, f x ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' mf.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (low x)]
    exact high x)

theorem comparison {F : Path A → ℝ} (mf : Measurable F) (hf : ∀ x, F x ∈ Icc (0:ℝ) 1) :
    |(∫ x, F x ∂p.μ) -
      (∫ y, ∫ x, s.h (collar r x).1 (collar r y).2 * F (splice 0 (x,y)) ∂p.μ ∂p.μ)| ≤ ε := by
  let Q := joint p.μ 0
  let f := fun x => (p.μ.rnDeriv Q x).toReal
  let g := fun x => s.h (collar r x).1 (collar r x).2
  have mg : Measurable g := (measurable_of_countable
    (fun z : Word A r × Word A r => s.h z.1 z.2)).comp (collar_m r)
  have ig : Integrable g Q := bound_int mg (fun x => s.nn _ _) (fun x => s.high _ _)
  have aux {w : Path A → ℝ} (hw : Integrable w Q) :
      Integrable (fun x => w x * F x) Q := by
    refine hw.norm.mono' (hw.aestronglyMeasurable.mul mf.aestronglyMeasurable) ?_
    filter_upwards with x
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf x).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf x).2
  have fr : Integrable f Q := rn_integrable _ _
  have eq : (∫ x, g x * F x ∂Q) =
      (∫ y, ∫ x, s.h (collar r x).1 (collar r y).2 * F (splice 0 (x,y)) ∂p.μ ∂p.μ) := by
    have m := (mg.mul mf).aestronglyMeasurable (μ := Q)
    have i := (integrable_map_measure m (measurable_splice _).aemeasurable).mp (aux ig)
    simp only [Function.comp_def] at i
    rw [show Q = (p.μ.prod p.μ).map (splice 0) from rfl,
      integral_map (measurable_splice _).aemeasurable m,integral_prod_symm _ i]
    simp only [g,collar_splice]
  rw [←eq,←integral_toReal_rnDeriv_mul p.ac,←integral_sub (aux fr) (aux ig),
    ←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((ig.sub fr).abs) ?_).trans s.error
  filter_upwards with x
  change ‖f x * F x - g x * F x‖ ≤ |g x - f x|
  rw [←sub_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf x).1,abs_sub_comm]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf x).2

end Seam

end Bridge
end CutOverlaps.History.Junction
end

/-! For fixed end events the surviving matrix coefficient is evaluated on any spelling of the required total length. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open scoped RealInnerProductSpace
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : A → E ≃ₗᵢ[ℝ] E} {u v b : E} {m n r : ℕ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A}

variable {S T : Set (Path A)}

theorem pinned (tr : CommonStates.Readout.Trivial p.pair) (pos : AllLetters p)
    (ms : MeasurableSet S) (rd : Reads r (bit T))
    (v : E) (hb : Blind g b) (eq : ∀ z, Blind g z → ⟪u,z⟫ = ⟪b,z⟫)
    (x₀ : Path A) :
    Tendsto (fun n : ℕ =>
      (∫ x, bit S x * bit T (shift n x) * ⟪u,product g x (n+r) v⟫ ∂p.μ) -
        p.μ.real S * p.μ.real T * ⟪b,product g x₀ (n+r) v⟫) atTop (𝓝 0) := by
  let f := fun x => bit S x • u - p.μ.real S • b
  let h := fun x => bit T x • product g x r v
  let C := ‖u‖ + ‖p.μ.real S • b‖ + ‖v‖ + 1
  have mf : Measurable f := ((bit_m ms).smul measurable_const).sub measurable_const
  have hc : ∀ z, Blind g z → (∫ x, ⟪f x,z⟫ ∂p.μ) = 0 :=
    fun z hz => prefix_center p ms _ _ _ (eq z hz)
  have rh : Reads r h := by
    intro x y e
    unfold h
    rw [rd x y e,show product g x r = product g y r from product_reads g r x y e]
  have cf (x) : ‖f x‖ ≤ C := by
    have le : ‖bit S x • u‖ ≤ ‖u‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (bit_abs _ _)
    refine (norm_sub_le _ _).trans ?_
    unfold C
    linarith only [le,norm_nonneg v]
  have ch (x) : ‖h x‖ ≤ C := by
    unfold h
    rw [norm_smul,Real.norm_eq_abs,LinearIsometryEquiv.norm_map]
    refine (mul_le_of_le_one_left (norm_nonneg _) (bit_abs _ _)).trans ?_
    unfold C
    linarith only [norm_nonneg u,norm_nonneg (p.μ.real S • b)]
  have mt : MeasurableSet T := by
    have e : T = bit T ⁻¹' {1} := by ext x; simp [bit,indicator]
    rw [e]
    exact rd.meas (measurableSet_singleton _)
  refine (finite_mixing tr pos mf hc rh (by unfold C;positivity : 0 < C) cf ch).congr'
    (Eventually.of_forall fun n => ?_)
  have i := (real_int p ((bit_m mt).comp (measurable_shift (n:ℤ)))
    (fun x => bit_abs T (shift n x))).mul_const
      (p.μ.real S * ⟪b,product g x₀ (n+r) v⟫)
  have e : (∫ x, bit T (shift n x) * (p.μ.real S * ⟪b,product g x₀ (n+r) v⟫) ∂p.μ) =
      p.μ.real S * p.μ.real T * ⟪b,product g x₀ (n+r) v⟫ := by
    rw [integral_mul_const,shifted_mass p mt]
    ring
  dsimp only [Function.comp_apply] at i ⊢
  rw [←e,←integral_sub (weighted_int p g u v ms mt n r) i]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [h,f,map_smul,←product_add,inner_sub_left,real_inner_smul_left,
    real_inner_smul_right,hb.coefficient x x₀]
  ring

end Bridge
end CutOverlaps.History.Junction
end

/-! The two boundary words suffice for local predictions at both ends of a long word. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {r n m : ℕ} {p : Law A}

def leftEdge (hr : r ≤ n) (w : Word A n) : Word A r :=
  fun j => w ⟨j.val, j.isLt.trans_le hr⟩

def rightEdge (hr : r ≤ n) (w : Word A n) : Word A r :=
  fun j => w ⟨j.val+(n-r),by omega⟩

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] in
theorem edges_path (hr : r ≤ n) (x : Path A) :
    leftEdge hr (block 0 n x) = (collar r x).2 ∧
    rightEdge hr (block 0 n x) = (collar r (shift n x)).1 := by
  refine ⟨rfl,funext fun j => ?_⟩
  simp only [rightEdge,block,collar,shift]
  congr 1
  omega

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] in
theorem first_glue (x y : Path A) :
    block 0 n (splice 0 (x,y)) = block 0 n y ∧
    exterior n (splice 0 (x,y)) = splice 0 (x,shift n y) := by
  refine ⟨funext fun j => ?_,funext fun j => ?_⟩
  · simp [block,splice]
  by_cases h : j < 0
  · simp [exterior,splice,h]
  simp [exterior,splice,h,shift,show ¬ j + n < (0:ℤ) by omega]

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] in
theorem final_glue (x y : Path A) (n : ℕ) :
    let z := shift (-(n:ℤ)) (splice 0 (x,y))
    block 0 n z = block 0 n (shift (-(n:ℤ)) x) ∧
    ∀ t, splice 0 (t,shift n z) = splice 0 (t,y) := by
  intro z
  refine ⟨funext fun j => ?_,fun t => funext fun j => ?_⟩
  · simp [z,block,shift,splice,show (j.val:ℤ) + -(n:ℤ) < 0 by omega]
  by_cases h : j < 0 <;> simp [z,shift,splice,h]

omit [MeasurableSingletonClass A] [Countable A] in
theorem undo_cut (p : Law A) {f : Path A → ℝ} (mf : Measurable f) (n : ℕ) :
    (∫ x, f (shift (-(n:ℤ)) x) ∂p.μ) = ∫ x, f x ∂p.μ := by
  have e := integral_map (measurable_shift (-(n:ℤ))).aemeasurable
    (μ := p.μ) mf.aestronglyMeasurable
  rw [(p.moves_back n).map_eq] at e
  exact e.symm

end Bridge
end CutOverlaps.History.Junction
end

/-! The prefix on the comparison side can be an arbitrary word, even a forbidden one. The total lengths on both sides agree. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open scoped RealInnerProductSpace
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : A → E ≃ₗᵢ[ℝ] E} {u v b : E} {m n r : ℕ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A}

variable {S T : Set (Path A)}

omit [MeasurableSpace E] [BorelSpace E] in
theorem insertion (tr : CommonStates.Readout.Trivial p.pair) (pos : AllLetters p)
    (ms : MeasurableSet S) (rd : Reads r (bit T))
    (g : A → E ≃ₗᵢ[ℝ] E) (u v : E) (x₀ : Path A) (m : ℕ) :
    Tendsto (fun n : ℕ =>
      (∫ x, bit S x * bit T (shift ((m+n-r:ℕ):ℤ) x) * ⟪u,product g x (m+n) v⟫ ∂p.μ) -
        p.μ.real S * p.μ.real T * (∫ x, ⟪u,product g x₀ m (product g x n v)⟫ ∂p.μ))
          atTop (𝓝 0) := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  obtain ⟨b,hb,eq⟩ := decompose g u
  have later : Tendsto (fun n : ℕ => m+n-r) atTop atTop :=
    tendsto_atTop.2 fun a => (eventually_ge_atTop (a+r)).mono fun _ h => by omega
  have first := (pinned tr pos ms rd v hb eq x₀).comp later
  obtain ⟨c,hc,hc'⟩ := hb.preimage x₀ m
  let U := product g x₀ m
  have rev (a z : E) : ⟪U.symm a,z⟫ = ⟪a,U z⟫ := U.symm.inner_map_eq_flip a z
  have old (z) (hz : Blind g z) : ⟪U.symm u,z⟫ = ⟪c,z⟫ := by
    have same : U c = b := hc' x₀
    rw [rev,eq _ (hz.forward x₀ m),←same,LinearIsometryEquiv.inner_map_map]
  have empty : Reads 0 (bit (univ : Set (Path A))) := by
    intro x y _
    simp [bit]
  have second := (pinned tr pos MeasurableSet.univ empty v hc old (shift m x₀)).const_mul
    (p.μ.real S * p.μ.real T)
  have limit := first.sub second
  rw [mul_zero,sub_zero] at limit
  refine limit.congr' ?_
  filter_upwards [eventually_ge_atTop r] with n hn
  have e : ⟪b,product g x₀ (m+n) v⟫ = ⟪c,product g (shift m x₀) n v⟫ := by
    rw [product_add,←hc' x₀,LinearIsometryEquiv.inner_map_map]
  simp only [Function.comp_apply,Nat.sub_add_cancel (show r ≤ m+n by omega),add_zero,
    show bit (univ : Set (Path A)) = fun _ => 1 by ext; simp [bit],
    probReal_univ,one_mul,rev,e]
  unfold U
  ring

end Bridge
end CutOverlaps.History.Junction
end

/-! Two independent half-lines are reweighted using the finite boundary strings. Only the first integral needs the row bound. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {r n m : ℕ} {p : Law A}

variable {ε : ℝ}
namespace Seam
variable (s : Seam p r ε)

def panel (a : Word A r) (H : Set (Path A)) (y : Path A) :=
  ∫ x, s.h (collar r x).1 a * bit H (splice 0 (x,y)) ∂p.μ

def model (a b : Word A r) (H : Set (Path A)) :=
  ∫ y, s.h b (collar r y).2 * s.panel a H y ∂p.μ

variable (a b : Word A r) {H : Set (Path A)}

theorem panel_meas (mh : MeasurableSet H) : Measurable (s.panel a H) := by
  have me : Measurable fun z : Path A × Path A =>
      s.h (collar r z.1).1 a * bit H (splice 0 z) :=
    ((measurable_of_countable (fun u => s.h u a)).comp
      ((collar_m _).fst.comp measurable_fst)).mul ((bit_m mh).comp (measurable_splice 0))
  exact me.stronglyMeasurable.integral_prod_left'.measurable

theorem panel_unit (mh : MeasurableSet H) (y : Path A) : s.panel a H y ∈ Icc (0:ℝ) 1 := by
  let f := fun x => s.h (collar r x).1 a
  have fm : Measurable f :=
    (measurable_of_countable (fun u => s.h u a)).comp (collar_m _).fst
  have fi : Integrable f p.μ := bound_int fm (fun _ => s.nn _ _) (fun _ => s.high _ _)
  have bg := (bit_m mh).comp ((measurable_splice 0).comp (measurable_id.prodMk
    (measurable_const (a := y))))
  have low (x : Path A) := mul_nonneg (s.nn (collar r x).1 a) (bit_range H (splice 0 (x,y))).1
  have high (x : Path A) := mul_le_of_le_one_right
    (s.nn (collar r x).1 a) (bit_range H (splice 0 (x,y))).2
  exact ⟨integral_nonneg low,(integral_mono
    (bound_int (fm.mul bg) low (fun x => (high x).trans (s.high _ _))) fi high).trans (s.row a)⟩

theorem right_meas (b : Word A r) :
    Measurable (fun y : Path A => s.h b (collar r y).2) :=
  (measurable_of_countable (s.h b)).comp (collar_m _).snd

theorem right_bound (mh : MeasurableSet H) (y : Path A) :
    s.h b (collar r y).2 * s.panel a H y ∈ Icc (0:ℝ) s.M :=
  ⟨mul_nonneg (s.nn _ _) (s.panel_unit a mh y).1,
    (mul_le_of_le_one_right (s.nn _ _) (s.panel_unit a mh y).2).trans (s.high _ _)⟩

theorem model_bound (mh : MeasurableSet H) :
    s.model a b H ∈ Icc (0:ℝ) s.M := by
  have low := fun y => (s.right_bound a b mh y).1
  have high := fun y => (s.right_bound a b mh y).2
  have i := bound_int ((s.right_meas b).mul (s.panel_meas a mh)) low high (μ := p.μ)
  refine ⟨integral_nonneg low,?_⟩
  simpa [model] using integral_mono i (integrable_const s.M) high

end Seam

end Bridge
end CutOverlaps.History.Junction
end
