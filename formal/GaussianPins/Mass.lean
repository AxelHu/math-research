import GaussianPins.Sizing

/-!
# Prefix probabilities and Hausdorff mass
-/
noncomputable section
open Metric MeasureTheory Measure Set Filter Topology
open scoped NNReal ENNReal
namespace GaussianPins
variable {m : ℕ} [NeZero m]

def symbolic {n : ℕ} (w : Fin n → Fin m) : Set (ℕ → Fin m) :=
  {x | ∀ i : Fin n, x i = w i}

def fill {n : ℕ} (w : Fin n → Fin m) (i : ℕ) : Fin m := if h : i < n then w ⟨i,h⟩ else 0

lemma symbolic_pi {n : ℕ} (w : Fin n → Fin m) : symbolic w =
    (Finset.range n : Set ℕ).pi (fun i => {fill w i}) := by
  ext x
  constructor
  · intro hx i hi
    have h : i < n := Finset.mem_range.mp hi
    simpa [fill,h] using hx ⟨i,h⟩
  · intro hx i
    have h := hx i.val (Finset.mem_range.mpr i.isLt)
    simpa [fill,i.isLt] using h

lemma symbolic_meas {n : ℕ} (w : Fin n → Fin m) : MeasurableSet (symbolic w) := by
  rw [symbolic_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => measurableSet_singleton _)

lemma mass {n : ℕ} (w : Fin n → Fin m) :
    productLaw m (symbolic w) = (m:ℝ≥0∞)⁻¹ ^ n := by
  rw [symbolic_pi,productLaw,infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  have h (i : ℕ) : symbol m {fill w i} = (m:ℝ≥0∞)⁻¹ := by
    rw [symbol,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp [PMF.uniformOfFintype_apply]
  simp only [h,Finset.prod_const,Finset.card_range]

namespace System
variable (S : System m)

def wordMap : (n : ℕ) → (Fin n → Fin m) → ℂ → ℂ
  | 0, _, z => z
  | n+1, w, z => S.step (w 0) (wordMap n (fun i => w i.succ) z)

omit [NeZero m] in
lemma word_sim (n : ℕ) (w : Fin n → Fin m) (x y : ℂ) :
    dist (S.wordMap n w x) (S.wordMap n w y) = S.N⁻¹ ^ n * dist x y := by
  induction n with
  | zero => simp [wordMap]
  | succ n ih =>
    rw [wordMap,wordMap,S.similarity,ih,pow_succ',mul_assoc]

omit [NeZero m] in
lemma inside_word (n : ℕ) (w : Fin n → Fin m) :
    S.cyl n w ⊆ S.wordMap n w '' S.attractor := by
  induction n with
  | zero =>
    rintro _ ⟨x,_,rfl⟩
    exact ⟨S.code x,mem_range_self _,rfl⟩
  | succ n ih =>
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,he⟩ := ih (fun i => w i.succ)
      (show S.code (fun i => x (i+1)) ∈ S.cyl n (fun i => w i.succ) from
        ⟨_,fun i => hx i.succ,rfl⟩)
    refine ⟨y,hy,?_⟩
    rw [wordMap,he,S.shift x,show x 0 = w 0 from hx 0]

lemma cyl_mass {a : ℝ} (ha : 0 < a) (hm : S.N ^ a = m)
    {n : ℕ} (w : Fin n → Fin m) :
    hausdorffMeasure a (S.cyl n w) ≤
      hausdorffMeasure a S.attractor * productLaw m (symbolic w) := by
  let K : ℝ≥0 := ⟨S.N⁻¹ ^ n,pow_nonneg (inv_nonneg.mpr S.pos.le) _⟩
  have hl : LipschitzWith K (S.wordMap n w) :=
    LipschitzWith.of_dist_le_mul (fun x y => (S.word_sim n w x y).le)
  refine (measure_mono (S.inside_word n w)).trans
    ((hl.hausdorffMeasure_image_le ha.le S.attractor).trans_eq ?_)
  rw [mass,mul_comm,← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ (K:ℝ) from K.property) ha.le]
  have hp := S.pos
  have e : ((K:ℝ)^a) = ((m:ℝ)^n)⁻¹ := by
    change (S.N⁻¹ ^ n)^a = _
    rw [inv_pow,Real.inv_rpow (by positivity),← Real.rpow_natCast_mul hp.le,
      mul_comm (n:ℝ) a, Real.rpow_mul_natCast hp.le,hm]
  have hmp : 0 < (m:ℝ) := hm ▸ Real.rpow_pos_of_pos hp a
  rw [e,ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast, ENNReal.inv_pow]

end System
end GaussianPins
