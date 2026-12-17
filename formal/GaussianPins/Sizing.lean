import GaussianPins.Reading
import GaussianPins.Law

/-!
# Exact dimension via prefix covers
-/
noncomputable section
open Metric MeasureTheory Measure Set Filter Topology
open scoped NNReal ENNReal
namespace GaussianPins.System
variable {m : ℕ} (S : System m)

def diamBound : ℝ := 2*(S.C / (1 - S.N⁻¹))

lemma diamBound_nonneg : 0 ≤ S.diamBound :=
  mul_nonneg (by norm_num) (div_nonneg S.hC (sub_pos.mpr S.small).le)

lemma prefix_bound (n : ℕ) (x y : ℕ → Fin m) (h : ∀ j < n, x j = y j) :
    dist (S.code x) (S.code y) ≤ (S.N^n)⁻¹ * S.diamBound := by
  induction n generalizing x y with
  | zero =>
    rw [pow_zero,inv_one,one_mul,diamBound,Complex.dist_eq]
    exact (norm_sub_le _ _).trans (by linarith [S.code_bound x,S.code_bound y])
  | succ n ih =>
    rw [S.shift x,S.shift y,h 0 (Nat.succ_pos _),S.similarity,pow_succ,mul_inv_rev,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih _ _ (fun j hj => h _ (Nat.succ_lt_succ hj)))
      (inv_nonneg.mpr S.pos.le)

def cyl (n : ℕ) (w : Fin n → Fin m) :=
  S.code '' {x | ∀ i : Fin n, x i = w i}

lemma cyl_cover (n : ℕ) : S.attractor ⊆ ⋃ w, S.cyl n w := by
  rintro _ ⟨x,rfl⟩
  exact mem_iUnion.mpr ⟨fun i => x i, x, fun _ => rfl, rfl⟩

lemma cyl_diam (n : ℕ) (w : Fin n → Fin m) :
    ediam (S.cyl n w) ≤ ENNReal.ofReal ((S.N^n)⁻¹ * S.diamBound) := by
  apply ediam_le_of_forall_dist_le
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact S.prefix_bound _ _ _ (fun j hj => (hx ⟨j,hj⟩).trans (hy ⟨j,hj⟩).symm)

theorem finite_measure {a : ℝ} (ha : 0 < a) (hm : S.N ^ a = m) :
    hausdorffMeasure a S.attractor ≠ ∞ := by
  let r (n : ℕ) := ENNReal.ofReal ((S.N^n)⁻¹ * S.diamBound)
  have ht : Tendsto r atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt S.hN)
    simpa [r,Function.comp_def] using (ENNReal.tendsto_ofReal (h.mul_const S.diamBound))
  have hN := S.pos
  have hp : 0 < (m:ℝ) := hm ▸ Real.rpow_pos_of_pos hN a
  have hb := S.diamBound_nonneg
  have h (n : ℕ) :
      (∑ i, ediam (S.cyl n i) ^ a) ≤ ENNReal.ofReal (S.diamBound ^ a) := by
    refine (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => ENNReal.rpow_le_rpow (S.cyl_diam n i) ha.le)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
      nsmul_eq_mul,← ENNReal.ofReal_natCast,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) ha.le,← ENNReal.ofReal_mul (by positivity),
      Nat.cast_pow,Real.mul_rpow (by positivity) hb, Real.inv_rpow (by positivity),
      ← Real.rpow_natCast_mul hN.le, mul_comm (n:ℝ) a, Real.rpow_mul_natCast hN.le,
      hm,← mul_assoc,mul_inv_cancel₀ (pow_pos hp _).ne',one_mul]
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := S.diamBound ^ a)) ?_
  refine (hausdorffMeasure_le_liminf_sum a S.attractor r ht S.cyl
    (Eventually.of_forall S.cyl_diam) (Eventually.of_forall S.cyl_cover)).trans ?_
  exact liminf_le_of_frequently_le (Eventually.of_forall h).frequently

theorem similarity_dimension {a : ℝ≥0} (ha : 0 < a) (hm : S.N ^ (a:ℝ) = m)
    {g : ℝ} (hg : S.Spaced g) (hk : 1 < m) : dimH S.attractor = a :=
  le_antisymm (dimH_le_of_hausdorffMeasure_ne_top (S.finite_measure ha hm))
    (S.dimension_lower hg ha hm hk)

end GaussianPins.System
