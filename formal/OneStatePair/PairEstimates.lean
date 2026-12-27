import Unbounded

/-!
# Reading a row inside a longer path
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts Module
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows
open Scheme

variable {Ω I : Type*} [MeasurableSpace Ω]

def weighted (μ : Measure Ω) (B : Set Ω) (X : Report Ω I) :=
  μ.real B * Report.H (ProbabilityTheory.cond μ B) X

def pairs (L : ℕ) := Finset.range L ×ˢ Finset.range L

def count (B : ℕ × ℕ → Set Ω) (L : ℕ) (x : Ω) :=
  (∑ u ∈ pairs L, (B u).indicator (fun _ => (1:ℝ)) x) / (L:ℝ)^2

def rowMean (μ : Measure Ω) (B : ℕ × ℕ → Set Ω) (L : ℕ) (X : Report Ω I) :=
  (∑ u ∈ pairs L, weighted μ (B u) X) / (L:ℝ)^2

variable {A : Type*} [MeasurableSpace A] {p : Law A}

def share (p : Law A) (s t : ℕ) := p.μ.real (p.cell s) * p.μ.real (p.cell t)

def edge (p : Law A) (s t m : ℕ) :=
  {x | p.state x = s ∧ p.state (shift m x) = t}

def window (p : Law A) (s t n L : ℕ) (u : ℕ × ℕ) :=
  {x | p.state (shift u.1 x) = s ∧ p.state (shift (L+n+u.2 : ℕ) x) = t}

def length (n L : ℕ) (u : ℕ × ℕ) := (L-u.1) + n + u.2

def span (n L : ℕ) := L+n+L

theorem edge_m (p : Law A) (s t m : ℕ) : MeasurableSet (edge p s t m) :=
  (p.cell_m s).inter ((measurable_shift _ ) (p.cell_m t))

theorem window_m (p : Law A) (s t n L : ℕ) (u : ℕ × ℕ) :
    MeasurableSet (window p s t n L u) :=
  ((measurable_shift _) (p.cell_m s)).inter ((measurable_shift _) (p.cell_m t))

variable [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

def row (d : Scheme p E) (s t m : ℕ) :=
  weighted p.μ (edge p s t m) (d.representative m)

def central (d : Scheme p E) (n L : ℕ) :=
  (d.representative n).pull (measurable_shift L)

def mean (d : Scheme p E) (s t n L : ℕ) :=
  (∑ u ∈ pairs L, row d s t (length n L u)) / (L:ℝ)^2

end CutOverlaps.History.Junction.Witness.Windows
end

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts Module
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows
open Scheme

theorem weighted_pull {Ω Δ I : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ]
    [Countable I] {μ : Measure Ω} {ν : Measure Δ} {g : Δ → Ω}
    (m : MeasurePreserving g ν μ) {B : Set Ω} (h : MeasurableSet B) (X : Report Ω I) :
    weighted ν (g ⁻¹' B) (X.pull m.measurable) = weighted μ B X := by
  have hν : MeasurePreserving g (ProbabilityTheory.cond ν (g ⁻¹' B))
      (ProbabilityTheory.cond μ B) := by
    unfold ProbabilityTheory.cond
    rw [m.measure_preimage h.nullMeasurableSet]
    exact (m.restrict_preimage h).smul_measure _
  unfold weighted
  rw [m.measureReal_preimage h.nullMeasurableSet,Report.h_pull hν]

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

def middle (d : Scheme p E) (s t n L : ℕ) (u : ℕ × ℕ) :=
  weighted p.μ (window p s t n L u)
    ((d.representative (length n L u)).pull (measurable_shift u.1))

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem shifted_edge (p : Law A) (s t n L : ℕ) (u : ℕ × ℕ) (hu : u ∈ pairs L) :
    window p s t n L u = shift u.1 ⁻¹' edge p s t (length n L u) := by
  have lt := Finset.mem_range.mp (Finset.mem_product.mp hu).1
  have eq : u.1 + length n L u = L+n+u.2 := by unfold length; omega
  ext x
  simp only [window,edge,mem_preimage,mem_setOf_eq,add_at,←Nat.cast_add,eq]

omit [Nonempty A] in
theorem middle_eq (d : Scheme p E) (s t n L : ℕ) (u : ℕ × ℕ) (hu : u ∈ pairs L) :
    middle d s t n L u = row d s t (length n L u) := by
  unfold middle row
  rw [shifted_edge p s t n L u hu]
  exact weighted_pull (p.moves u.1) (edge_m p s t _) _

end CutOverlaps.History.Junction.Witness.Windows
end

/-!
# Comparing a window average with the full entropy

The rows can overlap and need not cover the sample space. Their pointwise
coverage is compared with a fixed density in L¹. Each conditioning error
costs at most one bit per row. The uniform prediction on the report alphabet
bounds the contribution of the large information values.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Witness.Windows

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [Nonempty I]

/-- Replacing one weighted row entropy by its share of the unconditional
information changes the result by at most one bit. -/
theorem weighted_error (μ : Measure Ω) [IsProbabilityMeasure μ]
    {B : Set Ω} (m : MeasurableSet B) (X : Report Ω I) :
    |weighted μ B X - ∫ x in B, Report.info μ X x ∂μ| ≤ 1 := by
  by_cases zero : μ B = 0
  · simp [weighted,Measure.restrict_eq_zero.mpr zero,measureReal_def,zero]
  let ν := ProbabilityTheory.cond μ B
  haveI : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure zero
  have pos : 0 < μ.real B := ENNReal.toReal_pos zero (measure_ne_top _ _)
  have eq : ENNReal.ofReal (μ.real B) • ν = μ.restrict B := by
    rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    ext C mc
    rw [Measure.smul_apply,smul_eq_mul,mul_comm,Measure.restrict_apply mc,inter_comm]
    exact ProbabilityTheory.cond_mul_eq_inter m C μ
  have dom : ENNReal.ofReal (μ.real B) • ν ≤ μ := eq.trans_le Measure.restrict_le_self
  have cost := (Report.uniform μ X).1
  have low := mul_le_mul_of_nonneg_left (Ledger.component_cost cost pos dom).2 pos.le
  have high := mul_le_mul_of_nonneg_left (Ledger.component_upper cost pos dom) pos.le
  have one : μ.real B * bits (μ.real B) ≤ 1 := by
    have ub : μ.real B ≤ 1 := measureReal_le_one
    exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ub)
      (bits_nonneg (sub_nonneg.mpr ub) (sub_le_self _ pos.le)))).trans
        (Ledger.flag_bound pos.le ub)
  change |μ.real B * Report.H ν X - ∫ x in B, Report.info μ X x ∂μ| ≤ 1
  rw [← eq,integral_smul_measure,ENNReal.toReal_ofReal pos.le,smul_eq_mul,abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr low)]
  rw [mul_add] at high
  linarith only [high,one]

/-- Uniform prediction bounds the information charged to a signed test
of magnitude at most one. The correction depends on neither the test
nor the alphabet size. -/
theorem signed_info (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Report Ω I)
    {f : Ω → ℝ} (hf : Integrable f μ) (bound : ∀ x, |f x| ≤ 1) :
    |∫ x, f x * Report.info μ X x ∂μ| ≤
      (∫ x, |f x| ∂μ) * (Real.log (Fintype.card I) / Real.log 2) + 2 := by
  let N := (Fintype.card I : ℝ)
  have np : 0 < N := by unfold N; positivity
  let q : I → ℝ := fun _ => N⁻¹
  have total : ∑' i, q i ≤ 1 := by
    rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact (mul_inv_cancel₀ np.ne').le
  obtain ⟨ir,cost⟩ := Report.ratio_estimate μ X (q := q)
    (fun _ => (inv_pos.mpr np).le) (hasSum_fintype q).summable 1 total
  let c := Real.log N / Real.log 2
  have major : ∀ᵐ x ∂μ, |f x * Report.info μ X x| ≤
      |f x| * c + Report.ratio μ X q x / Real.log 2 := by
    filter_upwards [Report.live μ X] with x hx
    have nn : 0 ≤ Report.ratio μ X q x := div_nonneg (inv_pos.mpr np).le hx.le
    have cmp : Report.info μ X x ≤ c + Report.ratio μ X q x / Real.log 2 := by
      have h := Report.compare hx (inv_pos.mpr np)
      rw [show bits N⁻¹ = c by simp [bits,c]] at h
      exact h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
        (sub_le_self _ zero_le_one) log_two_pos.le))
    rw [abs_mul,abs_of_nonneg (show 0 ≤ Report.info μ X x from Report.bits_nn μ X _)]
    apply (mul_le_mul_of_nonneg_left cmp (abs_nonneg _)).trans
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left (div_nonneg nn log_two_pos.le) (bound x))
  have u := hf.abs.mul_const c
  have v := ir.div_const (Real.log 2)
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (ae_of_all _ fun x => abs_nonneg _) (u.add v) major).trans ?_)
  rw [integral_add' u v,integral_mul_const,integral_div]
  refine add_le_add le_rfl ((div_le_div_of_nonneg_right cost log_two_pos.le).trans ?_)
  have l := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at l
  exact (div_le_iff₀ log_two_pos).mpr (by linarith only [l])

private theorem pairs_size (L : ℕ) : ((pairs L).card : ℝ) = (L:ℝ)^2 := by
  simp [pairs,sq]

omit [MeasurableSpace Ω] in
private theorem count_range (B : ℕ × ℕ → Set Ω) {L : ℕ} (hl : 0 < L)
    (x : Ω) : 0 ≤ count B L x ∧ count B L x ≤ 1 := by
  have pos : 0 < (L:ℝ)^2 := by positivity
  unfold count
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) x) pos.le
  apply (div_le_one pos).mpr
  refine (Finset.sum_le_card_nsmul _ _ (1:ℝ) ?_).trans_eq ?_
  · intro u _
    by_cases h : x ∈ B u <;> simp [h]
  rw [nsmul_eq_mul,mul_one,pairs_size]

private theorem integrate_count (μ : Measure Ω) (B : ℕ × ℕ → Set Ω)
    (m : ∀ u, MeasurableSet (B u)) (L : ℕ) {g : Ω → ℝ} (ig : Integrable g μ) :
    Integrable (fun x => count B L x * g x) μ ∧
    (∫ x, count B L x * g x ∂μ) =
      (∑ u ∈ pairs L, ∫ x in B u, g x ∂μ) / (L:ℝ)^2 := by
  have eq : (fun x => count B L x * g x) =
      fun x => (∑ u ∈ pairs L, (B u).indicator g x) / (L:ℝ)^2 := by
    funext x
    rw [count,div_mul_eq_mul_div,Finset.sum_mul]
    simp only [← Set.indicator_mul_left,one_mul]
  have h (u) (_ : u ∈ pairs L) : Integrable ((B u).indicator g) μ := ig.indicator (m u)
  rw [eq]
  refine ⟨(integrable_finset_sum _ h).div_const _,?_⟩
  rw [integral_div,integral_finset_sum _ h]
  simp only [integral_indicator (m _)]

private theorem mean_error (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℕ × ℕ → Set Ω) (m : ∀ u, MeasurableSet (B u)) {L : ℕ}
    (hl : 0 < L) (X : Report Ω I) :
    |rowMean μ B L X - ∫ x, count B L x * Report.info μ X x ∂μ| ≤ 1 := by
  have eq := (integrate_count μ B m L (Report.uniform μ X).1).2
  have pos : 0 < (L:ℝ)^2 := by positivity
  rw [rowMean,eq,← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos pos]
  apply (div_le_one pos).mpr
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_card_nsmul _ _ (1:ℝ) (fun u _ => weighted_error μ (m u) X)).trans_eq ?_
  rw [nsmul_eq_mul,mul_one,pairs_size]

/-- Coverage may fluctuate arbitrarily. Only its mean absolute deviation
from the proposed density enters the entropy comparison. -/
theorem mean_compare (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℕ × ℕ → Set Ω) (m : ∀ u, MeasurableSet (B u)) {L : ℕ} (hl : 0 < L)
    (X : Report Ω I) {ρ : ℝ} (lo : 0 ≤ ρ) (hi : ρ ≤ 1) :
    |rowMean μ B L X - ρ * Report.H μ X| ≤
      (∫ x, |count B L x - ρ| ∂μ) * (Real.log (Fintype.card I) / Real.log 2) + 3 := by
  have ic : Integrable (count B L) μ := by
    simpa only [mul_one] using (integrate_count μ B m L (integrable_const (1:ℝ))).1
  have diff : Integrable (fun x => count B L x - ρ) μ := ic.sub (integrable_const _)
  have bound (x) : |count B L x - ρ| ≤ 1 := by
    obtain ⟨a,b⟩ := count_range B hl x
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ lo).trans b,(sub_le_self _ a).trans hi⟩
  have cmp := signed_info μ X diff bound
  have i : Integrable (Report.info μ X) μ := (Report.uniform μ X).1
  have j := (integrate_count μ B m L i).1
  simp only [sub_mul] at cmp
  rw [integral_sub j (i.const_mul ρ),integral_const_mul] at cmp
  refine (abs_sub_le _ (∫ x, count B L x * Report.info μ X x ∂μ) _).trans ?_
  unfold Report.H
  linarith only [mean_error μ B m hl X,cmp]

end CutOverlaps.History.Junction.Witness.Windows
end

/-! Squeezing one translated row between a full table and a central block.
The two padding words are priced literally under the conditional law.
The inner row has fixed endpoints, while the outer table needs a tag. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts Module
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows
open Scheme

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
variable {ν : Measure (Path A)} [IsProbabilityMeasure ν]

/-- A canonical spelling between two literal pieces. Only the lengths of the
outer pieces matter for their cost, even for a nonstationary input law. -/
private theorem padded (d : Scheme p E) (ν : Measure (Path A)) [IsProbabilityMeasure ν]
    (l a n b L : ℕ) (left : a ≤ L) (right : b ≤ L) :
    d.priced ν l (a+n+b)
      (Report.H ν ((d.representative n).pull (measurable_shift (l+a : ℕ))) +
        2*(L:ℝ)*symbol A) := by
  have center : d.priced ν (l+a) n
      (Report.H ν ((d.representative n).pull (measurable_shift (l+a : ℕ)))) :=
    ⟨d.representative n,d.canonical n,le_rfl⟩
  have glued := d.concatenate (d.concatenate (d.raw_price ν l a) center)
    (d.raw_price ν (l+(a+n)) b)
  have l₁ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr left) (symbol_nn A)
  have l₂ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr right) (symbol_nn A)
  exact d.higher glued (by linarith only [l₁,l₂])

private theorem tagged_price (d : Scheme p E) (ac : ν ≪ p.μ) {n : ℕ} {r : ℝ}
    (priced : d.priced ν 0 n r) (j : ℕ) :
    Report.H ν (table d n j) ≤ r + tagPrice j := by
  obtain ⟨X,x,b⟩ := priced
  have mp : MeasurePreserving (shift (↑(0 : ℕ))) ν ν := by
    rw [Nat.cast_zero,shift_zero]
    exact MeasurePreserving.id ν
  rw [Report.h_pull mp] at b
  have good := ac.ae_le x
  obtain ⟨i,sub⟩ := Report.combined (Report.uniform ν (tag p n j)).1
    (Report.uniform ν X).1
  rw [add_comm r]
  refine (Report.finer i ?_).2.trans
    (sub.trans (add_le_add (Report.uniform ν (tag p n j)).2 b))
  filter_upwards [good] with a ha
  filter_upwards [good] with z hz
  intro e
  have t : tag p n j z = tag p n j a := congrArg Prod.fst e
  have w : X z = X a := congrArg Prod.snd e
  by_cases c : z ∈ bad p n j <;> by_cases f : a ∈ bad p n j
  · rw [missing d c,missing d f]
  · rw [tag_bad c,tag_good f] at t
    contradiction
  · rw [tag_good c,tag_bad f] at t
    contradiction
  rw [tag_good c,tag_good f,Option.some.injEq,Subtype.mk.injEq] at t
  refine (table_eq d c f).mpr ⟨t,(d.representative_eq n t).mpr ?_⟩
  rw [ends_val,ends_val,Prod.mk.injEq] at t
  rw [←t.1,←t.2] at ha
  rw [w] at hz
  exact d.same_trans hz (d.same_symm ha)

/-- When the conditional law fixes the endpoints, the canonical word
can be recovered from any valid spelling without a tag. -/
private theorem fixed_price (d : Scheme p E) (ac : ν ≪ p.μ)
    {l n : ℕ} {r : ℝ} (priced : d.priced ν l n r) {z : ℕ × ℕ}
    (fixed : ∀ᵐ x ∂ν, ends p n (shift l x) = z) :
    Report.H ν ((d.representative n).pull (measurable_shift l)) ≤ r := by
  obtain ⟨X,x,b⟩ := priced
  have valid := ac.ae_le ((p.moves l).quasiMeasurePreserving.ae x)
  refine (Report.finer (Report.uniform ν (X.pull (measurable_shift l))).1 ?_).2.trans b
  filter_upwards [fixed,valid] with a fa ha
  filter_upwards [fixed,valid] with y fy hy
  intro same
  change X (shift l y) = X (shift l a) at same
  have e := fy.trans fa.symm
  apply (d.representative_eq n e).mpr
  rw [ends_val,ends_val,Prod.mk.injEq] at e
  rw [←e.1,←e.2] at ha
  rw [same] at hy
  exact d.same_trans hy (d.same_symm ha)

private theorem weigh_price {w x y c : ℝ} (lo : 0 ≤ w) (hi : w ≤ 1)
    (nn : 0 ≤ c) (le : x ≤ y + c) : w*x ≤ w*y + c := by
  have b := mul_le_mul_of_nonneg_left le lo
  rw [mul_add] at b
  exact b.trans (add_le_add le_rfl (mul_le_of_le_one_left nn hi))

/-- The window fixes the endpoints of its translated row. The outer
table needs at most one extra tag, regardless of the window mass. -/
theorem sandwich (d : Scheme p E) (s t n L : ℕ) (u : ℕ × ℕ) (hu : u ∈ pairs L) :
    weighted p.μ (window p s t n L u) (table d (span n L) (span n L)) ≤
      row d s t (length n L u) + 2*(L:ℝ)*symbol A + tagPrice (span n L) ∧
    row d s t (length n L u) ≤ weighted p.μ (window p s t n L u) (central d n L)
      + 2*(L:ℝ)*symbol A := by
  have left := (Finset.mem_range.mp (Finset.mem_product.mp hu).1).le
  have right := (Finset.mem_range.mp (Finset.mem_product.mp hu).2).le
  have pad_nn : 0 ≤ 2*(L:ℝ)*symbol A := mul_nonneg (by positivity) (symbol_nn A)
  have tag_nn : 0 ≤ tagPrice (span n L) := by
    have one : (1:ℝ) ≤ Fintype.card (Label (span n L)) := by
      exact_mod_cast Fintype.card_pos (α := Label (span n L))
    exact div_nonneg (Real.log_nonneg one) log_two_pos.le
  rw [←middle_eq d s t n L u hu]
  unfold middle weighted
  by_cases null : p.μ (window p s t n L u) = 0
  · simp only [measureReal_def,null,ENNReal.toReal_zero,zero_mul,zero_add]
    exact ⟨add_nonneg pad_nn tag_nn,pad_nn⟩
  let q := ProbabilityTheory.cond p.μ (window p s t n L u)
  haveI : IsProbabilityMeasure q := ProbabilityTheory.cond_isProbabilityMeasure null
  have ac : q ≪ p.μ := ProbabilityTheory.cond_absolutelyContinuous
  constructor
  · have full : u.1 + length n L u + (L-u.2) = span n L := by
      unfold length span
      omega
    have out := padded d q 0 u.1 (length n L u) (L-u.2) L left (Nat.sub_le _ _)
    rw [full,zero_add] at out
    have price := tagged_price d ac out (span n L)
    rw [add_assoc] at price ⊢
    exact weigh_price measureReal_nonneg measureReal_le_one (add_nonneg pad_nn tag_nn) price
  have fixed : ∀ᵐ x ∂q, ends p (length n L u) (shift u.1 x) = (s,t) := by
    apply ProbabilityTheory.ae_cond_of_forall_mem (window_m p s t n L u)
    intro x hx
    rw [shifted_edge p s t n L u hu] at hx
    exact Prod.ext hx.1 hx.2
  have inner := padded d q u.1 (L-u.1) n u.2 L (Nat.sub_le _ _) right
  rw [Nat.add_sub_of_le left] at inner
  exact weigh_price measureReal_nonneg measureReal_le_one pad_nn
    (fixed_price d ac inner fixed)

end CutOverlaps.History.Junction.Witness.Windows
end

/-!
# Uniform coverage by pairs of endpoint windows

The normalized pair count factors into two state frequencies. Ergodicity
controls each frequency in mean, and stationarity preserves the error of
the translated frequency, uniformly in the gap.
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows

variable {A : Type*} [MeasurableSpace A]

private def visits (p : Law A) (s : ℕ) : Path A → ℝ :=
  (p.cell s).indicator (fun _ => 1)

private def frequency (p : Law A) (s L : ℕ) :=
  Average.avg (shift 1) (visits p s) L

private theorem visits_bounds (p : Law A) (s : ℕ) (x : Path A) :
    0 ≤ visits p s x ∧ visits p s x ≤ 1 := by
  by_cases h : x ∈ p.cell s <;> simp [visits, h]

private theorem frequency_bounds (p : Law A) (s : ℕ) {L : ℕ} (hL : 0 < L)
    (x : Path A) : 0 ≤ frequency p s L x ∧ frequency p s L x ≤ 1 := by
  rw [frequency, Average.avg, Drift.path_total]
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => (visits_bounds p s _).1)
    (Nat.cast_nonneg _), ?_⟩
  apply (div_le_iff₀ (Nat.cast_pos.mpr hL)).mpr
  calc
    _ ≤ ∑ _i ∈ Finset.range L, (1:ℝ) :=
      Finset.sum_le_sum fun _ _ => (visits_bounds p s _).2
    _ = _ := by simp

private theorem factor_count (p : Law A) (s t n L : ℕ) (x : Path A) :
    count (window p s t n L) L x =
      frequency p s L x * frequency p t L (shift (L+n : ℕ) x) := by
  simp only [count, pairs, frequency, Average.avg, Drift.path_total,
    Finset.sum_product, div_mul_div_comm, sq]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have step : shift ((L+n+j : ℕ) : ℤ) x = shift j (shift (L+n : ℕ) x) := by
    rw [Nat.cast_add, shift_add]
    rfl
  simp only [window, visits, Law.cell, Set.indicator_apply, mem_setOf_eq, step]
  by_cases h : p.state (shift i x) = s <;> simp [h]

private def frequency_deviation (p : Law A) (s L : ℕ) (x : Path A) :=
  |frequency p s L x - p.μ.real (p.cell s)|

private theorem visits_int (p : Law A) (s : ℕ) : Integrable (visits p s) p.μ :=
  (integrable_const _).indicator (p.cell_m s)

private theorem frequency_deviation_int (p : Law A) (s L : ℕ) : Integrable (frequency_deviation p s L) p.μ :=
  ((Average.int_avg p.erg.toMeasurePreserving (visits_int p s) L).sub
    (integrable_const _)).abs

private theorem frequency_deviation_limit (p : Law A) (s : ℕ) :
    Tendsto (fun L => ∫ x, frequency_deviation p s L x ∂p.μ) atTop (𝓝 0) := by
  have m : Measurable (visits p s) := measurable_const.indicator (p.cell_m s)
  have lim := Average.mean p.erg m (visits_int p s) (fun x => (visits_bounds p s x).1)
  have e : (∫ x, visits p s x ∂p.μ) = p.μ.real (p.cell s) := by
    rw [visits, integral_indicator (p.cell_m s), setIntegral_const, smul_eq_mul, mul_one]
  rw [e] at lim
  exact lim

private theorem pair_bound (a b c d : ℝ) (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1) :
    |a*b - c*d| ≤ |a-c| + |b-d| := by
  rw [show a*b - c*d = (a-c)*b + c*(b-d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hb.1, abs_of_nonneg hc.1]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb.2)
    (mul_le_of_le_one_left (abs_nonneg _) hc.2)

/-- The threshold for the window length is independent of the intervening gap.
No mixing or independence of the two state observations is required. -/
theorem coverage (p : Law A) (s t : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ n : ℕ,
      (∫ x, |count (window p s t n L) L x - share p s t| ∂p.μ) < ε := by
  have lim := (frequency_deviation_limit p s).add (frequency_deviation_limit p t)
  rw [zero_add] at lim
  filter_upwards [eventually_gt_atTop (0:ℕ), lim.eventually (gt_mem_nhds pos)]
    with L hL small
  intro n
  have i := frequency_deviation_int p s L
  have j := frequency_deviation_int p t L
  have move := p.moves (L+n)
  have k := move.integrable_comp_of_integrable j
  have same : (∫ x, frequency_deviation p t L (shift (L+n : ℕ) x) ∂p.μ) =
      ∫ x, frequency_deviation p t L x ∂p.μ := by
    have m : Integrable (frequency_deviation p t L) (p.μ.map (shift (L+n : ℕ))) := by
      rwa [move.map_eq]
    have eq := integral_map move.measurable.aemeasurable m.aestronglyMeasurable
    rwa [move.map_eq, eq_comm] at eq
  refine lt_of_le_of_lt (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) (i.add k) ?_) ?_
  · apply Eventually.of_forall
    intro x
    change |count (window p s t n L) L x - share p s t| ≤
      frequency_deviation p s L x + frequency_deviation p t L (shift (L+n : ℕ) x)
    rw [factor_count, share]
    exact pair_bound _ _ _ _ (frequency_bounds p t hL _) ⟨measureReal_nonneg, measureReal_le_one⟩
  rw [integral_add' i k]
  change (∫ x, frequency_deviation p s L x ∂p.μ) + (∫ x, frequency_deviation p t L (shift (L+n : ℕ) x) ∂p.μ) < ε
  rwa [same]

end CutOverlaps.History.Junction.Witness.Windows
end
