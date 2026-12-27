import OneStatePair.WindowRatio

/-!
# The actual mass of letters in a moving window

Swapping the two offsets after reflection makes the length-weighted
average a convex combination of ordinary sliding means. All bounds below
are independent of the central length. No mixing rate is used.
This supplement uses the source and library of paper 346 unchanged.
-/

noncomputable section
open MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre

def block (q : ℕ → ℝ) (r L : ℕ) :=
  ∑ i ∈ Finset.range L, q (i+r)

def weight (n i : ℕ) : ℝ := n + 1 + 2 * (i:ℝ)

private theorem reflected (q : ℕ → ℝ) (n L : ℕ) :
    (∑ u ∈ pairs L, q (length n L u)) =
    ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, q (j+(n+1+i)) := by
  rw [pairs, Finset.sum_product, ← Finset.sum_range_reflect
    (fun i => ∑ j ∈ Finset.range L, q (length n L (i,j))) L]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
  have := Finset.mem_range.mp hi
  simp only [length]
  congr 1
  omega

theorem weight_total (n L : ℕ) :
    ∑ i ∈ Finset.range L, weight n i = (n + (L:ℝ)) * L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, weight]
    ring

/-- The same length-L blocks control the visits and the letters. -/
theorem tilt (q : ℕ → ℝ) (n L : ℕ) :
    (∑ u ∈ pairs L, q (length n L u) * (length n L u : ℝ)) =
      ∑ i ∈ Finset.range L, weight n i * block q (n+1+i) L := by
  rw [reflected (fun k => q k * (k:ℝ)) n L]
  let f (i j : ℕ) := weight n i * q (j+(n+1+i))
  have swap : (∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, f j i) =
      ∑ i ∈ Finset.range L, weight n i * block q (n+1+i) L := by
    rw [Finset.sum_comm]
    simp only [block, Finset.mul_sum, f]
  calc
    _ = ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, (f i j + f j i) / 2 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [f, weight]
      rw [show i+(n+1+j) = j+(n+1+i) by omega]
      push_cast
      ring
    _ = _ := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
      rw [swap]
      simp only [f, block, Finset.mul_sum]
      ring

private theorem weighted_error {q : ℕ → ℝ} {L : ℕ} {a e : ℝ}
    (bounds : ∀ r, |block q r L - L * a| ≤ L * e)
    (w : ℕ → ℝ) (nn : ∀ i, 0 ≤ w i) (n : ℕ) :
    |(∑ i ∈ Finset.range L, w i * block q (n+1+i) L)
         - (∑ i ∈ Finset.range L, w i) * (L * a)| ≤
      (∑ i ∈ Finset.range L, w i) * (L * e) := by
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [← mul_sub, abs_mul, abs_of_nonneg (nn i)]
  exact mul_le_mul_of_nonneg_left (bounds _) (nn i)

variable {A : Type*} [MeasurableSpace A] {p : Law A}

private theorem half {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℝ} (ig : Integrable g μ) (zero : (∫ x, g x ∂μ) = 0)
    {E : Set Ω} (me : MeasurableSet E) :
    |∫ x in E, g x ∂μ| ≤ (∫ x, |g x| ∂μ) / 2 := by
  have h : (∫ x in E, g x ∂μ) = ∫ x, E.indicator g x - g x / 2 ∂μ := by
    rw [integral_sub (ig.indicator me) (ig.div_const 2), integral_indicator me,
      integral_div, zero, zero_div, sub_zero]
  rw [h, ← integral_div]
  refine abs_integral_le_integral_abs.trans (le_of_eq (integral_congr_ae ?_))
  apply Eventually.of_forall
  intro x
  change |E.indicator g x - g x / 2| = |g x| / 2
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx, show g x - g x / 2 = g x / 2 by ring, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  · rw [Set.indicator_of_notMem hx, zero_sub, abs_neg, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]

def flag (p : Law A) (s : ℕ) := (p.cell s).indicator (fun _ => (1:ℝ))

def centred (p : Law A) (s L : ℕ) (x : Path A) :=
  Average.avg (shift 1) (flag p s) L x - p.μ.real (p.cell s)

def error (p : Law A) (s L : ℕ) := (∫ x, |centred p s L x| ∂p.μ) / 2

private theorem flag_int (p : Law A) (s : ℕ) : Integrable (flag p s) p.μ :=
  (integrable_const _).indicator (p.cell_m s)

private theorem flag_mean (p : Law A) (s : ℕ) :
    (∫ x, flag p s x ∂p.μ) = p.μ.real (p.cell s) := by
  rw [flag, integral_indicator_const _ (p.cell_m s), smul_eq_mul, mul_one]

private theorem int_centred (p : Law A) (s L : ℕ) :
    Integrable (centred p s L) p.μ :=
  (Average.int_avg p.erg.toMeasurePreserving (flag_int p s) L).sub (integrable_const _)

private theorem centred_zero (p : Law A) (s : ℕ) {L : ℕ} (hl : 0 < L) :
    (∫ x, centred p s L x ∂p.μ) = 0 := by
  have m : Measurable (flag p s) := measurable_const.indicator (p.cell_m s)
  have hp := p.erg.toMeasurePreserving
  unfold centred
  rw [integral_sub (Average.int_avg hp (flag_int p s) L) (integrable_const _),
    Average.average_integral hp m (flag_int p s) L hl, flag_mean, integral_const]
  simp

theorem error_zero (p : Law A) (s : ℕ) : Tendsto (error p s) atTop (𝓝 0) := by
  have m : Measurable (flag p s) := measurable_const.indicator (p.cell_m s)
  have lim := Average.mean p.erg m (flag_int p s)
    (fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  rw [flag_mean] at lim
  simpa only [zero_div] using lim.div_const 2

private theorem shifted_integral (p : Law A) {f : Path A → ℝ}
    (hf : Integrable f p.μ) (r : ℕ) :
    (∫ x, f (shift r x) ∂p.μ) = ∫ x, f x ∂p.μ := by
  have m : Integrable f (p.μ.map (shift r)) := by rwa [(p.moves r).map_eq]
  have eq := integral_map (p.moves r).measurable.aemeasurable m.aestronglyMeasurable
  rwa [(p.moves r).map_eq, eq_comm] at eq

theorem terminal (p : Law A) (s t r : ℕ) {L : ℕ} (hl : 0 < L) :
    |block (Rows.mass p s t) r L / L - share p s t| ≤ error p t L := by
  have it := flag_int p t
  have term (i : ℕ) :
      (∫ x in p.cell s, flag p t (shift i (shift r x)) ∂p.μ) =
        Rows.mass p s t (i+r) := by
    have eq : (fun x => flag p t (shift i (shift r x))) =
        (shift (A := A) (↑(i+r)) ⁻¹' p.cell t).indicator (fun _ => (1:ℝ)) := by
      funext x
      rw [Nat.add_comm i r]
      simp only [flag, Nat.cast_add, shift_add, Set.indicator, Set.mem_preimage, Function.comp_apply]
    rw [eq, setIntegral_indicator ((p.moves (i+r)).measurable (p.cell_m t)),
      setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have ia : Integrable (fun x => Average.avg (shift 1) (flag p t) L (shift r x)) p.μ :=
    (p.moves r).integrable_comp_of_integrable (Average.int_avg p.erg.toMeasurePreserving it L)
  have id : block (Rows.mass p s t) r L / L - share p s t =
      ∫ x in p.cell s, centred p t L (shift r x) ∂p.μ := by
    unfold centred
    rw [integral_sub ia.restrict (integrable_const _), setIntegral_const, smul_eq_mul]
    simp only [Average.avg, Drift.path_total, integral_div]
    have ip (i : ℕ) : Integrable (fun x => flag p t (shift i (shift r x)))
        (p.μ.restrict (p.cell s)) :=
      ((p.moves r).integrable_comp_of_integrable
        ((p.moves i).integrable_comp_of_integrable it)).restrict
    rw [integral_finset_sum _ (fun i _ => ip i)]
    simp only [term, block, share]
  have h := int_centred p t L
  rw [id]
  have zero : (∫ x, centred p t L (shift r x) ∂p.μ) = 0 :=
    (shifted_integral p h r).trans (centred_zero p t hl)
  refine (half ((p.moves r).integrable_comp_of_integrable h) zero (p.cell_m s)).trans_eq ?_
  exact congrArg (· / 2) (shifted_integral p h.abs r)

theorem initial (p : Law A) (s t r : ℕ) {L : ℕ} (hl : 0 < L) :
    |block (Rows.mass p s t) r L / L - share p s t| ≤ error p s L := by
  let N := r + (L-1)
  let B := shift (A:=A) N ⁻¹' p.cell t
  have mb : MeasurableSet B := (p.moves N).measurable (p.cell_m t)
  have val : p.μ.real B = p.μ.real (p.cell t) :=
    (p.moves N).measureReal_preimage (p.cell_m t).nullMeasurableSet
  have term (i : ℕ) (hi : i ∈ Finset.range L) :
      (∫ x in B, flag p s (shift i x) ∂p.μ) = Rows.mass p s t (L-1-i+r) := by
    let k := L-1-i+r
    have ik : i+k = N := by
      have := Finset.mem_range.mp hi
      dsimp [k, N]
      omega
    have eq : (fun x => flag p s (shift i x)) =
        (shift (A := A) i ⁻¹' p.cell s).indicator (fun _ => (1:ℝ)) := rfl
    have cells : B ∩ (shift i ⁻¹' p.cell s) = shift i ⁻¹' edge p s t k := by
      ext x
      have step : shift (A := A) k (shift i x) = shift N x := by
        rw [← ik, Nat.cast_add i k, shift_add (↑i) (↑k)]
        rfl
      simp only [B, edge, Law.cell, Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, step]
      exact and_comm
    rw [eq, setIntegral_indicator ((p.moves i).measurable (p.cell_m s)), setIntegral_const,
      smul_eq_mul, mul_one, cells, (p.moves i).measureReal_preimage (edge_m p s t k).nullMeasurableSet]
    rfl
  have id : block (Rows.mass p s t) r L / L - share p s t =
      ∫ x in B, centred p s L x ∂p.μ := by
    have it := flag_int p s
    have ia := Average.int_avg p.erg.toMeasurePreserving it L
    unfold centred
    rw [integral_sub ia.restrict (integrable_const _), setIntegral_const, smul_eq_mul, val]
    simp only [Average.avg, Drift.path_total, integral_div]
    have ip (i : ℕ) : Integrable (fun x => flag p s (shift i x)) (p.μ.restrict B) :=
      ((p.moves i).integrable_comp_of_integrable it).restrict
    rw [integral_finset_sum _ (fun i _ => ip i),
        Finset.sum_congr (show Finset.range L = Finset.range L from rfl) term,
        Finset.sum_range_reflect (fun i => Rows.mass p s t (i+r)) L]
    rw [mul_comm (p.μ.real (p.cell t)), block, share]
  rw [id]
  exact half (int_centred p s L) (centred_zero p s hl) mb

def bound (p : Law A) (s t L : ℕ) := min (error p s L) (error p t L)

theorem uniform_block (p : Law A) (s t r : ℕ) {L : ℕ} (hl : 0 < L) :
    |block (Rows.mass p s t) r L - L * share p s t| ≤ L * bound p s t L := by
  have e := le_min (initial p s t r hl) (terminal p s t r hl)
  have pos : 0 < (L:ℝ) := by positivity
  rw [show block (Rows.mass p s t) r L / L - share p s t =
      (block (Rows.mass p s t) r L - L * share p s t) / L by field_simp, abs_div, abs_of_pos pos] at e
  simpa [mul_comm, bound] using (div_le_iff₀ pos).mp e

private theorem normalise {x a b d : ℝ} (hd : 0 < d)
    (e : |x - d * a| ≤ d * b) : |x / d - a| ≤ b := by
  rw [show x / d - a = (x - d * a) / d by field_simp, abs_div, abs_of_pos hd]
  exact (div_le_iff₀ hd).mpr ((mul_comm b d).symm ▸ e)

theorem visits_bound (p : Law A) (s t n : ℕ) {L : ℕ} (hl : 0 < L) :
    |visits p s t n L / (L:ℝ)^2 - share p s t| ≤ bound p s t L := by
  apply normalise (by positivity)
  rw [visits, reflected]
  have h := weighted_error (fun r => uniform_block p s t r hl)
    (fun _ => 1) (fun _ => zero_le_one) n
  simpa only [one_mul, Finset.sum_const, nsmul_eq_mul, Finset.card_range,
    mul_one, ← mul_assoc, sq, block] using h

theorem letters_bound (p : Law A) (s t n : ℕ) {L : ℕ} (hl : 0 < L) :
    |letters p s t n L / ((n + (L:ℝ))*L^2) - share p s t| ≤ bound p s t L := by
  apply normalise (by positivity)
  rw [letters, tilt]
  have h := weighted_error (fun r => uniform_block p s t r hl) (weight n)
    (by intro i; unfold weight; positivity) n
  rw [weight_total] at h
  simpa only [← mul_assoc, sq] using h

variable {I : Type*} {l : Filter I} {L : I → ℕ}

theorem wide_mass (p : Law A) (s t : ℕ) (n : I → ℕ) (wide : Tendsto L l atTop) :
    Tendsto (fun i => visits p s t (n i) (L i) / (L i:ℝ)^2) l (𝓝 (share p s t)) ∧
    Tendsto (fun i => letters p s t (n i) (L i) / ((n i + (L i:ℝ))*L i^2)) l
      (𝓝 (share p s t)) := by
  have lim := (error_zero p t).comp wide
  constructor
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
    filter_upwards [wide.eventually (eventually_gt_atTop 0)] with i hi
    rw [Real.norm_eq_abs]
    exact (visits_bound p s t (n i) hi).trans (min_le_right _ _)
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
    filter_upwards [wide.eventually (eventually_gt_atTop 0)] with i hi
    rw [Real.norm_eq_abs]
    exact (letters_bound p s t (n i) hi).trans (min_le_right _ _)

theorem wide_mean {s t : ℕ} (hs : s ∈ p.active) (ht : t ∈ p.active)
    (n : I → ℕ) (wide : Tendsto L l atTop) :
    Tendsto (fun i => letters p s t (n i) (L i) / visits p s t (n i) (L i) /
      (n i + (L i:ℝ))) l (𝓝 1) := by
  have h := wide_mass p s t n wide
  have pos := (share_pos hs ht).ne'
  have result := h.2.div h.1 pos
  rw [div_self pos] at result
  refine result.congr' ?_
  filter_upwards [wide.eventually (eventually_gt_atTop 0), visits_pos hs ht n wide] with i hi ok
  have hpos : (0:ℝ) < L i := by exact_mod_cast hi
  simp only [Pi.div_apply]
  field_simp

theorem short_window (p : Law A) (s t n L : ℕ) (hv : 0 < visits p s t n L)
    (hk : 0 < (n:ℝ) + L) :
    |letters p s t n L / visits p s t n L / (n + (L:ℝ)) - 1| ≤
      (L:ℝ) / (n + (L:ℝ)) := by
  have h : |letters p s t n L - visits p s t n L * (n + (L:ℝ))| ≤
      visits p s t n L * L := by
    rw [letters, visits, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro u hu
    have nn : 0 ≤ Rows.mass p s t (length n L u) := measureReal_nonneg
    rw [← mul_sub, abs_mul, abs_of_nonneg nn]
    apply mul_le_mul_of_nonneg_left _ nn
    simp only [pairs, Finset.mem_product, Finset.mem_range] at hu
    have lo : (n:ℝ) ≤ length n L u := by
      exact_mod_cast (show n ≤ length n L u by unfold length; omega)
    have hi : (length n L u:ℝ) ≤ n + (L:ℝ) + L := by
      exact_mod_cast (show length n L u ≤ n + L + L by unfold length; omega)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [show letters p s t n L / visits p s t n L / (n + (L:ℝ)) - 1 =
      (letters p s t n L - visits p s t n L * (n + (L:ℝ))) /
        (visits p s t n L * (n + (L:ℝ))) by field_simp, abs_div, abs_of_pos (mul_pos hv hk)]
  apply (div_le_div_of_nonneg_right h (mul_pos hv hk).le).trans_eq
  field_simp

/-- Convergence for the actual samples of Section 7, without assuming
that the window width has a limit. -/
theorem mean_length {s t : ℕ} (hs : s ∈ p.active) (ht : t ∈ p.active)
    {n : I → ℕ} (grow : Tendsto (fun i => n i + L i) l atTop)
    (live : ∀ᶠ i in l, 0 < visits p s t (n i) (L i)) :
    Tendsto (fun i => (offsets p s t (n i) (L i)).averageLength /
      (n i + (L i:ℝ))) l (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  have wide : Tendsto (fun x : ℕ × ℕ => x.2) (comap Prod.snd atTop) atTop :=
    tendsto_comap
  have all := Metric.tendsto_nhds.mp (wide_mean hs ht Prod.fst wide) ε pos
  obtain ⟨M, good⟩ := eventually_atTop.mp (eventually_comap.mp all)
  have big : Tendsto (fun i => (n i:ℝ) + L i) l atTop := by
    simpa only [Function.comp_def, Nat.cast_add] using
      (tendsto_natCast_atTop_atTop (R:=ℝ)).comp grow
  filter_upwards [live, big.eventually (eventually_gt_atTop 0),
    big.eventually (eventually_gt_atTop ((M:ℝ) / ε))] with i hv hk far
  by_cases h : M ≤ L i
  · exact good (L i) h (n i,L i) rfl
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (short_window p s t (n i) (L i) hv hk) ?_
  have small : (L i:ℝ) < M := by exact_mod_cast not_le.mp h
  rw [div_lt_iff₀ hk, mul_comm]
  exact small.trans ((div_lt_iff₀ pos).mp far)

open Scheme Rows
variable [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
variable {s t : ℕ}

omit [Nonempty A] in
private theorem change_denominator (d : Scheme p E) {n L : ℕ}
    (hv : 0 < visits p s t n L) (z : ℝ) :
    (offsets p s t n L).reading s t d * (letters p s t n L / z) =
      (∑ u ∈ pairs L, row d s t (length n L u)) / z := by
  have pos : 0 < letters p s t n L := (offsets_valid hv).positive
  rw [ratio, ← mul_div_assoc, div_mul_cancel₀ _ pos.ne']

/-- The weighted number of visits times the nominal mean length gives the same
limiting rate, including along sequences of bounded widths. -/
theorem nominal_mean (d : Scheme p E) (hs : s ∈ p.active) (ht : t ∈ p.active)
    {n : I → ℕ} (grow : Tendsto (fun i => n i + L i) l atTop)
    (live : ∀ᶠ i in l, 0 < visits p s t (n i) (L i)) :
    Tendsto (fun i => (∑ u ∈ pairs (L i), row d s t (length (n i) (L i) u)) /
      (visits p s t (n i) (L i) * (n i + (L i:ℝ)))) l (𝓝 d.rate) := by
  have h := (offsets_long hs ht grow live).point hs ht d
  have lim := h.mul (mean_length hs ht grow live)
  rw [mul_one] at lim
  refine lim.congr' ?_
  filter_upwards [live] with i hi
  simp only [Sample.averageLength, div_div]
  exact change_denominator d hi _

/-- In a wide window the product of the stationary probabilities can
replace the observed mean mass. -/
theorem product_mean (d : Scheme p E) (hs : s ∈ p.active) (ht : t ∈ p.active)
    (n : I → ℕ) (wide : Tendsto L l atTop) :
    Tendsto (fun i => (∑ u ∈ pairs (L i), row d s t (length (n i) (L i) u)) /
      (((n i + (L i:ℝ)) * L i^2) * share p s t)) l (𝓝 d.rate) := by
  have h := (wide_long hs ht n wide).point hs ht d
  have lim := h.mul ((wide_mass p s t n wide).2.div_const (share p s t))
  rw [div_self (share_pos hs ht).ne', mul_one] at lim
  refine lim.congr' ?_
  filter_upwards [visits_pos hs ht n wide] with i hi
  simp only [div_div]
  exact change_denominator d hi _

/-- An error in the denominator gives the same additive control for
all quotient observations at once. This bound needs no gap hypothesis. -/
theorem perturbation (d : Scheme p E) {n L : ℕ}
    (hv : 0 < visits p s t n L) (z : ℝ) :
    |(∑ u ∈ pairs L, row d s t (length n L u)) / z -
      (offsets p s t n L).reading s t d| ≤ symbol A * |letters p s t n L / z - 1| := by
  let b := offsets p s t n L
  have ok : b.Valid p s t := offsets_valid hv
  have cap : |b.reading s t d| ≤ symbol A := by
    rw [Sample.reading, Sample.blend, abs_div, abs_of_pos ok.positive]
    apply (div_le_iff₀' ok.positive).mpr
    rw [Sample.total, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i hi
    rcases (b.nonneg i hi).eq_or_lt with zero | pos
    · simp [← zero]
    obtain ⟨length_pos, hit⟩ := ok.live i hi pos
    obtain ⟨nn, lim⟩ := read_limits d length_pos hit
    have w : 0 ≤ b.weight i * (b.size i:ℝ) :=
      mul_nonneg pos.le (Nat.cast_nonneg _)
    rw [abs_mul, abs_of_nonneg w, abs_of_nonneg nn]
    exact mul_le_mul_of_nonneg_left lim w
  rw [← change_denominator d hv z, ← mul_sub_one, abs_mul]
  exact mul_le_mul_of_nonneg_right cap (abs_nonneg _)

end CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre
end

section
open CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre
#print axioms tilt
#print axioms weight_total
#print axioms terminal
#print axioms initial
#print axioms error_zero
#print axioms uniform_block
#print axioms visits_bound
#print axioms letters_bound
#print axioms wide_mass
#print axioms wide_mean
#print axioms short_window
#print axioms mean_length
#print axioms nominal_mean
#print axioms product_mean
#print axioms perturbation
end
