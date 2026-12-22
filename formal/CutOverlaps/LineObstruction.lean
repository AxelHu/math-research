import CutOverlaps.LineBernoulli

/-!
Why a separate similarity proof is necessary. Even allowing all
the cuts, screening and conditioning in the finite experiment,
the derivatives of literal affine words have only polynomially
many values. The slopes and their signs may vary with the letter.
-/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Line
open Components Angles Dictionary Geometric Phase

variable {A : Type*} (m b : A → ℝ)

theorem derivative_word (n : ℕ) (w : Path A) (x : ℝ) :
    HasDerivAt (composeMaps (fun i z => m i * z + b i) n w)
      (∏ j ∈ Finset.range n, m (w j)) x := by
  induction n generalizing x with
  | zero =>
    rw [Finset.range_zero,Finset.prod_empty]
    exact hasDerivAt_id x
  | succ n ih =>
    have one : HasDerivAt (fun z => m (w n) * z + b (w n)) (m (w n)) x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (m (w n))).add_const (b (w n))
    rw [Finset.prod_range_succ]
    exact (ih _).comp x one

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (r : Realized (fun i z => m i * z + b i) segment Unit)

theorem price {l : ℕ} (μ : Measure (Word A l)) [IsProbabilityMeasure μ]
    (label : Cells (Word A l)) (L : ℕ) (y : Path A) :
    Cells.entropy μ univ ((modulus ℝ).cells r.observation L y) label ≤
      (Fintype.card A : ℝ) * (Real.log (l+1) / Real.log 2) := by
  let read := (modulus ℝ).vector (l := l) r.observation y
  let value (v : A → Fin (l+1)) := (modulus ℝ).value (∏ i, m i ^ (v i).val)
  let row (v : A → Fin (l+1)) :=
    {G : Word A l | (fun j => digit L 0 (read G j)) = fun j => digit L 0 (value v j)}
  have all : Cells.Lists ((modulus ℝ).cells r.observation L y) label
      (Fintype.card (A → Fin (l+1))) := by
    intro _
    refine ⟨Finset.univ.image row,Finset.card_image_le.trans_eq Finset.card_univ,?_⟩
    intro G _
    refine Finset.mem_image.mpr ⟨Similarity.tally l (extend G),Finset.mem_univ _,?_⟩
    have eq : read G = value (Similarity.tally l (extend G)) := by
      unfold read Readout.vector Angles.slope value
      rw [(derivative_word m b l (extend G) _).deriv,Similarity.scalars]
    change row _ = {H | (fun j => digit L 0 (read H j)) = fun j => digit L 0 (read G j)}
    rw [eq]
  have size : Fintype.card (A → Fin (l+1)) = (l+1)^Fintype.card A := by
    rw [Fintype.card_fun,Fintype.card_fin]
  have pos : 0 < Fintype.card (A → Fin (l+1)) := by rw [size]; positivity
  refine (all.price μ pos MeasurableSet.univ).trans_eq ?_
  rw [probReal_univ,one_mul,bits,size]
  push_cast
  rw [one_div,Real.log_inv,neg_neg,Real.log_pow,mul_div_assoc]

theorem no_angles_of_price {f : A → ℝ → ℝ} (z : Realized f segment Unit)
    (K : ℝ) (cost : ∀ {l L : ℕ} {label : Cells (Word A l)}, TestGeometry.Tight z.observation label L →
      ∀ μ : Measure (Word A l), IsProbabilityMeasure μ → ∀ y,
        Cells.entropy μ univ ((modulus ℝ).cells z.observation L y) label ≤
          (Fintype.card A : ℝ) * (Real.log (l+1) / Real.log 2) + K)
    (p : Process A) : ¬ FiniteAngles p z.observation (modulus ℝ) := by
  intro h
  obtain ⟨κ,pk,T,k,large⟩ := h (1/2) (by norm_num)
  let a : ℝ := Fintype.card A
  have small : Tendsto (fun n : ℕ => (K + a * (Real.log (T+1) / Real.log 2) +
      a * (Real.log (n+1) / Real.log 2)) / n) atTop (𝓝 0) := by
    have u : Tendsto (fun n : ℕ => (K + a * (Real.log (T+1) / Real.log 2)) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [add_div,zero_add] using u.add (Similarity.negligible a)
  obtain ⟨L,⟨e⟩,pl,le⟩ := (large.and ((eventually_gt_atTop 0).and
    (small.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)))).exists
  haveI : IsProbabilityMeasure (onWords p e.l e.pos) := pieces_probability p _ _ _
  have pos : 0 < (onWords p e.l e.pos) e.retained :=
    ENNReal.toReal_pos_iff.mp (pk.trans_le e.mass) |>.1
  haveI : IsProbabilityMeasure (ProbabilityTheory.cond (onWords p e.l e.pos) e.retained) :=
    ProbabilityTheory.cond_isProbabilityMeasure pos.ne'
  let y : Path A := fun _ => Classical.arbitrary A
  have bound := e.entropy y
  rw [←Cells.accepted_entropy _ _ _ (pk.trans_le e.mass)] at bound
  have est := bound.trans (cost e.together.tight _ inferInstance y)
  have cmp : (e.l : ℝ)+1 ≤ ((T:ℝ)+1)*(L+1) := by
    have hw : (e.l:ℝ) ≤ T*(L:ℝ) := by exact_mod_cast e.width
    nlinarith [Nat.cast_nonneg (α := ℝ) T,Nat.cast_nonneg (α := ℝ) L]
  have lc := Real.log_le_log (by positivity) cmp
  rw [Real.log_mul (by positivity) (by positivity)] at lc
  have high := est.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right lc log_two_pos.le) (Nat.cast_nonneg _)) _)
  rw [add_div,mul_add,Fintype.card_unit,Nat.cast_one] at high
  have strict := (div_lt_iff₀ (Nat.cast_pos.mpr pl)).mp le
  unfold a at strict
  linarith only [strict,high]

theorem no_angles (p : Process A) :
    ¬ FiniteAngles p r.observation (modulus ℝ) := by
  apply no_angles_of_price r 0 _ p
  intro l L label _ μ _ y
  simpa using price m b r μ label L y

end CutOverlaps.Line
