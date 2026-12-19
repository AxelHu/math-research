import ConditionalPowers.GPCollisionBlocks
import ConditionalPowers.OriginalSharpGP
import Mathlib.MeasureTheory.Measure.Prod

/-! From prefix collisions to a bound on the mass of large balls under
the true projected GP measure. No separation of projected words. -/

noncomputable section
namespace ConditionalPowers.GPMassEstimate

open MeasureTheory Metric Set GaussianPins GPWords GPCollisions GPCollisionBlocks
  OriginalSharpGP FibreMeasure
open scoped ENNReal

def addr (n : ℕ) (x : Stream) : Word n := fun i => x i.val
def obs (v : Circle) (x : Stream) := project v (tiny.code x)
def radius (n : ℕ) := (scale n)⁻¹

theorem rad_pos (n : ℕ) : 0 < radius n := inv_pos.mpr (scale_pos n)

theorem rad_lt {n : ℕ} (hn : 0 < n) : radius n < 1 :=
  inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) hn.ne')

theorem map (v : Circle) (S : Set ℝ) (mS : MeasurableSet S) :
    (sigma v).real S = (productLaw 169).real (obs v ⁻¹' S) := by
  rw [measureReal_def,measureReal_def,sigma,tiny.projected_law,
    Measure.map_apply ((continuous_project v).comp tiny.code_continuous).measurable mS]
  rfl

private theorem cover (n : ℕ) (A : Set Stream) (p : Word n → Prop)
    (hp : ∀ x ∈ A, p (addr n x)) :
    (productLaw 169).real A ≤ (∑ w, mark (p w)) / (169 : ℝ)^n := by
  classical
  let S := Finset.univ.filter p
  have sub : A ⊆ ⋃ w ∈ S, symbolic w := by
    intro x hx
    refine mem_iUnion.mpr ⟨addr n x,mem_iUnion.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hp x hx⟩,?_⟩⟩
    exact fun _ => rfl
  have h (w : Word n) : (productLaw 169).real (symbolic w) = ((169 : ℝ)^n)⁻¹ := by
    rw [measureReal_def,GaussianPins.mass]
    simp [inv_pow]
  refine (measureReal_mono sub (measure_ne_top (productLaw 169) _)).trans ((measureReal_biUnion_finset_le S symbolic).trans_eq ?_)
  simp only [h,Finset.sum_const,nsmul_eq_mul,mark,Finset.sum_boole,S,div_eq_mul_inv]

theorem error (n : ℕ) (v : Circle) (x : Stream) :
    |value v (addr n x) - scale n * (obs v x - project v zeroPoint)| ≤ 25 := by
  have same (j : ℕ) (h : j < n) : fill (addr n x) j = x j := by
    rw [fill,dif_pos h]
    rfl
  have b := tiny.prefix_bound n _ _ same
  rw [Complex.dist_eq] at b
  have bound : ‖tiny.code (fill (addr n x)) - tiny.code x‖ ≤ (scale n)⁻¹ * 25 := by
    exact b.trans (mul_le_mul_of_nonneg_left (show tiny.diamBound ≤ 25 by
      norm_num [System.diamBound,tiny]) (rad_pos n).le)
  rw [value,point,difference,← mul_sub,sub_sub_sub_cancel_right,obs,← difference,
    abs_mul,abs_of_pos (scale_pos n)]
  exact (mul_le_mul_of_nonneg_left ((projection_le v _).trans bound) (scale_pos n).le).trans_eq
    (mul_inv_cancel_left₀ (scale_pos n).ne' _)

theorem close (n : ℕ) (v : Circle) (x y : Stream) (h : obs v y ∈ ball (obs v x) (radius n)) :
    |value v (addr n x) - value v (addr n y)| ≤ 100 := by
  have b : |obs v y - obs v x| < (scale n)⁻¹ := by
    rw [← Real.dist_eq]
    exact h
  have h1 : |scale n * (obs v y - obs v x)| < 1 := by
    rw [abs_mul,abs_of_pos (scale_pos n)]
    exact (mul_lt_mul_of_pos_left b (scale_pos n)).trans_eq (mul_inv_cancel₀ (scale_pos n).ne')
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (error n v x),abs_le.mp (error n v y),abs_lt.mp h1]

theorem ball_bound (n : ℕ) (v : Circle) (x : Stream) :
    (sigma v).real (ball (obs v x) (radius n)) ≤
    (∑ u : Word n, near v (addr n x) u) / (169 : ℝ)^n := by
  rw [map v _ measurableSet_ball]
  exact cover n _ (fun w => |value v (addr n x) - value v w| ≤ 100)
    (fun y h => close n v x y h)

private theorem ball_mass (μ : Measure ℝ) [IsFiniteMeasure μ] (r : ℝ) :
    Measurable (fun z => μ.real (ball z r)) := by
  have m : MeasurableSet {p : ℝ × ℝ | dist p.2 p.1 < r} :=
    measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
  exact (measurable_measure_prodMk_left (ν:=μ) m).ennreal_toReal

theorem high (n : ℕ) (v : Circle) (B : ℝ) (hb : 0 ≤ B) :
    (sigma v).real {z | B ≤ (sigma v).real (ball z (radius n))} * B ≤ factor n v := by
  let d := (169 : ℝ)^n
  let row (w : Word n) := (∑ u : Word n, near v w u) / d
  let p (w : Word n) := B ≤ row w
  have bound (w : Word n) : mark (p w) * B ≤ row w := by
    by_cases h : p w
    · rw [yes h,one_mul]
      exact h
    rw [no h,zero_mul]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => mark_nonneg _) (by unfold d; positivity)
  have ms : MeasurableSet {z | B ≤ (sigma v).real (ball z (radius n))} :=
    measurableSet_le measurable_const (ball_mass _ _)
  rw [map v _ ms]
  have dp : 0 < d := by unfold d; positivity
  refine (mul_le_mul_of_nonneg_right (cover n _ p (fun x hx =>
    (show B ≤ (sigma v).real (ball (obs v x) (radius n)) from hx).trans
      (ball_bound n v x))) hb).trans ?_
  calc
    _ = (∑ w, mark (p w) * B) / d := by rw [← Finset.sum_mul,div_mul_eq_mul_div]
    _ ≤ (∑ w, row w) / d := div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => bound w) dp.le
    _ = count n v / d^2 := by simp only [row,← Finset.sum_div,count]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith [count_nonneg n v]) (sq_nonneg _)

/-- A bad lower local slope forces a heavy ball on the support. -/
theorem slope (v : Circle) {n : ℕ} (hn : 0 < n) (s : ℝ) :
    (sigma v).real {z | localSlope (sigma v) z (radius n) < s} * (radius n)^s ≤ factor n v := by
  have sub : {z | localSlope (sigma v) z (radius n) < s} ≤ᵐ[sigma v]
      {z | (radius n)^s ≤ (sigma v).real (ball z (radius n))} := by
    filter_upwards [Measure.support_mem_ae (μ:=sigma v)] with z hz
    intro h
    have hp : 0 < (sigma v).real (ball z (radius n)) :=
      ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).mp hz _
        (ball_mem_nhds _ (rad_pos n))).ne' (measure_ne_top _ _)
    change localSlope _ _ _ < _ at h
    rw [localSlope,div_lt_iff_of_neg (Real.log_neg (rad_pos n) (rad_lt hn))] at h
    exact ((Real.log_le_log_iff (Real.rpow_pos_of_pos (rad_pos n) s) hp).mp
      (by rw [Real.log_rpow (rad_pos n)]; exact h.le))
  have h := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)
  have pos := (Real.rpow_pos_of_pos (rad_pos n) s).le
  exact (mul_le_mul_of_nonneg_right h pos).trans (high n v _ pos)

end ConditionalPowers.GPMassEstimate
