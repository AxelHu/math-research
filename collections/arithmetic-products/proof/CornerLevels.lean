import CornerPositive

/-! Coding and finite covers of the projected attractor. In particular the
Hausdorff measure at the critical exponent is finite for all slopes. -/

noncomputable section
namespace CornerProjection.Ratio
open Set Filter MeasureTheory MeasureTheory.Measure Metric Topology
open scoped ENNReal NNReal MeasureTheory
open MultiplicativeConvolutions CompactSubsystemCoding

variable (p : Ratio)

abbrev Word (n : ℕ) := Fin n → Fin 4

def start (t : ℝ) : (n : ℕ) → Word n → ℝ
  | 0, _ => 0
  | n+1,w => p.piece t (w 0) (start t n fun i => w i.succ)

def atLevel (t : ℝ) {n : ℕ} (w : Word n) (x : ℝ) := p.start t n w + p.d^n * x

theorem level_step (t : ℝ) {n : ℕ} (w : Word (n+1)) (x : ℝ) :
    p.atLevel t w x = p.piece t (w 0) (p.atLevel t (fun i : Fin n => w i.succ) x) := by
  unfold atLevel
  rw [start, pow_succ']
  unfold piece
  ring

theorem drop_digit (t : ℝ) {x : ℝ} (hx : x ∈ p.image t) :
    ∃ i : Fin 4, ∃ y ∈ p.image t, x = p.piece t i y := by
  rcases hx with ⟨⟨_,_⟩,⟨⟨u,rfl⟩,⟨v,rfl⟩⟩,rfl⟩
  let z := (p.binary.code (tail u), p.binary.code (tail v))
  have hz : z ∈ p.dust := ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  refine ⟨digits.symm (u 0,v 0),proj t z,⟨z,hz,rfl⟩,?_⟩
  rw [p.commutes]
  congr 1
  simp only [liftDigit,Equiv.apply_symm_apply,z]
  exact Prod.ext (p.binary_step _) (p.binary_step _)

theorem decompose (t : ℝ) {x : ℝ} (hx : x ∈ p.image t) (n : ℕ) :
    ∃ w : Word n, ∃ y ∈ p.image t, x = p.atLevel t w y := by
  induction n generalizing x with
  | zero => exact ⟨Fin.elim0,x,hx,by simp [atLevel,start]⟩
  | succ n ih =>
    obtain ⟨j,x',hx',rfl⟩ := p.drop_digit t hx
    obtain ⟨w,y,hy,rfl⟩ := ih hx'
    refine ⟨Fin.cons j w,y,hy,?_⟩
    rw [p.level_step]
    simp

theorem level_mem (t : ℝ) {n : ℕ} (w : Word n) {x : ℝ} (hx : x ∈ p.image t) :
    p.atLevel t w x ∈ p.image t := by
  induction n with
  | zero => simpa only [atLevel,start,pow_zero,one_mul,zero_add] using hx
  | succ n ih =>
    rw [p.level_step]
    exact p.piece_mem _ _ (ih _)

theorem scaled_dist (t : ℝ) {n : ℕ} (w : Word n) (x y : ℝ) :
    dist (p.atLevel t w x) (p.atLevel t w y) = p.d^n * dist x y := by
  simp only [Real.dist_eq,atLevel,add_sub_add_left_eq_sub,← mul_sub,abs_mul,
    abs_of_pos (pow_pos p.pos n)]

theorem mass_scale (n : ℕ) :
    ENNReal.ofReal (p.d^n) ^ p.exponent 4 = ((4:ℝ≥0∞) ^ n)⁻¹ := by
  have hp := p.exponent_pos (m:=4) (by decide)
  rw [ENNReal.ofReal_pow p.pos.le,← ENNReal.rpow_natCast_mul, mul_comm,
    ENNReal.rpow_mul_natCast,ENNReal.ofReal_rpow_of_nonneg p.pos.le hp.le,
    p.price (by decide : 0 < (4 : ℕ)), ← ENNReal.ofReal_pow (by positivity),
    inv_pow, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
  norm_num

theorem critical_finite (t : ℝ) : p.critical t ≠ ⊤ := by
  let M := Metric.diam (p.image t)
  have hm : 0 ≤ M := diam_nonneg
  let V (n : ℕ) (w : Word n) := p.atLevel t w '' p.image t
  let r (n : ℕ) := ENNReal.ofReal (p.d^n*M)
  have ht : Tendsto r atTop (𝓝 0) := by
    have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one p.pos.le p.lt_one).mul_const M
    simpa using (ENNReal.continuous_ofReal.tendsto _).comp hl
  have he (n : ℕ) (w : Word n) : ediam (V n w) ≤ r n := by
    apply Metric.ediam_le_of_forall_dist_le
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [p.scaled_dist]
    exact mul_le_mul_of_nonneg_left
      (dist_le_diam_of_mem (p.compact_image t).isBounded hx hy) (pow_nonneg p.pos.le _)
  have hc (n : ℕ) : p.image t ⊆ ⋃ w, V n w := by
    intro x hx
    obtain ⟨w,y,hy,rfl⟩ := p.decompose t hx n
    exact mem_iUnion.mpr ⟨w,y,hy,rfl⟩
  have bound := hausdorffMeasure_le_liminf_sum (ι:=Word) (p.exponent 4) (p.image t) r ht V
    (Eventually.of_forall he) (Eventually.of_forall hc)
  have hp := p.exponent_pos (m:=4) (by decide)
  have hcost (n : ℕ) :
      ∑ w, ediam (V n w) ^ p.exponent 4 ≤ ENNReal.ofReal M ^ p.exponent 4 := by
    refine (Finset.sum_le_sum (fun w _ => ENNReal.rpow_le_rpow (he n w) hp.le)).trans_eq ?_
    have hcard : Fintype.card (Word n) = 4^n := by
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    rw [Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul]
    unfold r
    rw [ENNReal.ofReal_mul (pow_nonneg p.pos.le n),ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      p.mass_scale,← mul_assoc,Nat.cast_pow]
    norm_num [ENNReal.mul_inv_cancel]
  have hlim := liminf_le_liminf (f := atTop) (Eventually.of_forall hcost)
  rw [liminf_const] at hlim
  exact ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
    (bound.trans hlim)

end CornerProjection.Ratio
