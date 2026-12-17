import GaussianPins.Natural
import GaussianPins.Support
import GaussianPins.Singular
import GaussianPins.Twin

/-!
# Two planar projection phenomena with the same parameters

The statement uses only sets, similarities and measures on the plane.
Even the normalization of Hausdorff measure is included.
-/
noncomputable section
open Complex Set Metric MeasureTheory Measure
open scoped NNReal ENNReal
namespace GaussianPins

/-- A strongly separated similarity attractor of dimension s with
normalized Hausdorff measure μ. -/
def Regular {m : ℕ} (r : ℝ) (u : Circle) (s : ℝ≥0) (d : Fin m → ℂ)
    (A : Set ℂ) (μ : Measure ℂ) : Prop :=
  IsCompact A ∧ A.Nonempty ∧ dimH A = (s:ℝ≥0∞) ∧
  A = ⋃ i, (fun z => d i + (r:ℂ)*(u:ℂ)*z) '' A ∧
  (∀ i j, i ≠ j → Disjoint ((fun z => d i + (r:ℂ)*(u:ℂ)*z) '' A)
    ((fun z => d j + (r:ℂ)*(u:ℂ)*z) '' A)) ∧
  IsProbabilityMeasure μ ∧
  0 < hausdorffMeasure (s:ℝ) A ∧ hausdorffMeasure (s:ℝ) A ≠ ∞ ∧
    (hausdorffMeasure (s:ℝ)).restrict A = hausdorffMeasure (s:ℝ) A • μ

def TwinPlanar : Prop :=
  ∃ (m : ℕ) (r : ℝ) (u : Circle) (s : ℝ≥0) (d e : Fin m → ℂ)
    (A B : Set ℂ) (μ ν : Measure ℂ) (G : Set Circle),
    0 < r ∧ r < 1 ∧ DenseRange (fun k : ℕ => u^k) ∧ 1 < s ∧ s < 2 ∧
    Regular r u s d A μ ∧ Regular r u s e B ν ∧ IsGδ G ∧ Dense G ∧
    (∀ v ∈ G, volume (project v '' A) = 0 ∧ ν.map (project v) ⟂ₘ volume) ∧
    (∀ v : Circle, ∃ a b : ℝ, a < b ∧ Icc a b ⊆ project v '' B ∧
      Icc a b ⊆ (ν.map (project v)).support)

lemma System.regular {m : ℕ} [NeZero m] (S : System m)
    {s : ℝ≥0} (hs : 0 < s) (h : S.N ^ (s:ℝ) = m)
    {g : ℝ} (hg : S.Spaced g) (hk : 1 < m) :
    Regular S.N⁻¹ S.unit⁻¹ s S.digit S.attractor S.natural := by
  refine ⟨S.compact,⟨S.code (fun _ => 0),mem_range_self _⟩,
    S.similarity_dimension hs h hg hk,?_,?_,inferInstance,S.positive_mass hs h hg hk,
    S.finite_measure hs h, S.normalized hs h⟩
  · rw [← S.linear_part]
    exact S.self_similar
  · rw [← S.linear_part]
    exact fun _ _ h => S.disjoint_first hg h

open Twin

/-- End-to-end examples for both planar questions. -/
theorem twin_examples : TwinPlanar := by
  have hN := dark.hN
  have hM : dark.N < (size:ℝ) := by norm_num [dark,size,bankSize,m]
  have hM' : (size:ℝ) < dark.N^2 := by norm_num [dark,size,bankSize,m]
  have hp := zero_lt_one.trans (hN.trans hM)
  have hl := Real.log_pos hN
  have hs : 1 < Real.log size / Real.log dark.N :=
    (one_lt_div hl).mpr (Real.log_lt_log dark.pos hM)
  let s : ℝ≥0 := ⟨Real.log size / Real.log dark.N,by linarith⟩
  have h1 : 1 < s := hs
  have h2 : s < 2 := by
    change Real.log size / Real.log dark.N < 2
    apply (div_lt_iff₀ hl).mpr
    have e := Real.log_lt_log hp hM'
    rw [Real.log_pow] at e
    exact_mod_cast e
  have he : dark.N ^ (s:ℝ) = size := by
    rw [Real.rpow_def_of_pos dark.pos]
    change Real.exp (Real.log dark.N * (Real.log size / Real.log dark.N)) = _
    rw [mul_div_cancel₀ _ hl.ne',Real.exp_log hp]
  have hn : 1 < size := by exact_mod_cast hN.trans hM
  have hd := recurrent_rotation base_residue dark.base_as_product
  refine ⟨size,dark.N⁻¹,dark.unit⁻¹,s,dark.digit,bright.digit,dark.attractor,
    bright.attractor,dark.natural,bright.natural,recurrent dark.unit dark.N,
    inv_pos.mpr dark.pos,dark.small,dark.rotation_dense base_residue,h1,h2,
    dark.regular (zero_lt_one.trans h1) he dark_spaced hn,
    bright.regular (zero_lt_one.trans h1) he bright_spaced hn,
    recurrent_Gdelta _ _,recurrent_dense hd dark.pos,?_,?_⟩
  · intro v hv
    refine ⟨dark.null_projection dark.base_as_product base_lattice (fun _ => flat_lattice _ _)
      (by norm_num [dark,m]) hv,?_⟩
    exact bright.singular_projection base_lattice (fun _ => bank_lattice _ _) (t := 16) rfl
      (by norm_num [size,bankSize,m]) hv
  · intro v
    obtain ⟨c,hc⟩ := bright.intervals bright_net v
    refine ⟨_,_,?_,hc,hc.trans (bright.subset_support v)⟩
    norm_num [denom,m]
    linarith

end GaussianPins
