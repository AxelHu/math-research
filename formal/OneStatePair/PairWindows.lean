import OneStatePair.PairEstimates

/-!
# Entropy bounds for a schedule of offsets
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts Module
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows
open Scheme

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem share_upper (p : Law A) (s t : ℕ) : share p s t ≤ 1 :=
  mul_le_one₀ measureReal_le_one measureReal_nonneg measureReal_le_one

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem share_pos {s t : ℕ} (hs : s ∈ p.active) (ht : t ∈ p.active) :
    0 < share p s t :=
  mul_pos (ENNReal.toReal_pos hs (measure_ne_top _ _))
    (ENNReal.toReal_pos ht (measure_ne_top _ _))

theorem tag_nn (k : ℕ) : 0 ≤ tagPrice k := by
  have h : (1:ℝ) ≤ Fintype.card (Label k) := by
    exact_mod_cast Fintype.card_pos (α := Label k)
  exact div_nonneg (Real.log_nonneg h) log_two_pos.le

def logSize (I : Type*) [Fintype I] := Real.log (Fintype.card I) / Real.log 2

theorem log_word (A : Type*) [Fintype A] (n : ℕ) :
    logSize (Word A n) = n * symbol A := by
  simp only [logSize,Word,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow,
    mul_div_assoc,symbol]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem log_table (n k : ℕ) :
    logSize (Option (↥(box k) × Word A n)) ≤ tagPrice k + n * symbol A := by
  have bound : (Fintype.card (Option (↥(box k) × Word A n)) : ℝ) ≤
      (Fintype.card (Label k) : ℝ) * Fintype.card (Word A n) := by
    norm_cast
    change _ ≤ Fintype.card (Option (↥(box k))) * _
    rw [Fintype.card_option,Fintype.card_prod,Fintype.card_option,add_mul,one_mul]
    exact Nat.add_le_add_left (Fintype.card_pos (α := Word A n)) _
  rw [←log_word A n]
  unfold logSize tagPrice
  rw [←add_div,←Real.log_mul (by positivity) (by positivity)]
  exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) bound) log_two_pos.le

omit [Nonempty A] in
theorem central_entropy (d : Scheme p E) (n L : ℕ) :
    Report.H p.μ (central d n L) = d.free p.μ n :=
  Report.h_pull (p.moves L) _

omit [Nonempty A] in
theorem rate_nn (d : Scheme p E) : 0 ≤ d.rate := by
  have hit : d.prices.Nonempty := ⟨_,⟨⟨1,by decide⟩,rfl⟩⟩
  apply le_csInf hit
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (integral_nonneg fun _ => Report.bits_nn _ _ _) (Nat.cast_nonneg _)

/-- A fixed table on the outside block dominates every shorter rate,
up to the single truncation error for the long block. -/
theorem table_lower (d : Scheme p E) {n N : ℕ} (hn : 0 < N) (le : n ≤ N) :
    n * d.rate ≤ Report.H p.μ (table d N N) + N * overhead p N N := by
  have step := (d.at_most hn).trans (upper_free d hn N)
  have hp : 0 < (N:ℝ) := by positivity
  have h := mul_le_mul_of_nonneg_left step hp.le
  rw [mul_add,mul_div_cancel₀ _ hp.ne'] at h
  have htag : 0 ≤ Report.H p.μ (tag p N N) := integral_nonneg fun _ => Report.bits_nn _ _ _
  unfold cost at h
  refine (mul_le_mul_of_nonneg_right (by exact_mod_cast le : (n:ℝ) ≤ N) (rate_nn d)).trans ?_
  linarith only [h,htag]

theorem average_bounded {L : ℕ} (hl : 0 < L) {f g : ℕ × ℕ → ℝ} {c : ℝ}
    (bound : ∀ u ∈ pairs L, f u ≤ g u + c) :
    (∑ u ∈ pairs L, f u) / (L:ℝ)^2 ≤ (∑ u ∈ pairs L, g u) / (L:ℝ)^2 + c := by
  have b := Finset.sum_le_sum bound
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at b
  have card : ((pairs L).card : ℝ) = (L:ℝ)^2 := by simp [pairs,pow_two]
  rw [card] at b
  have hp : 0 < (L:ℝ)^2 := by positivity
  apply (div_le_div_of_nonneg_right b hp.le).trans
  rw [add_div,mul_div_cancel_left₀ _ hp.ne']

omit [MeasurableSingletonClass A] in
theorem tag_le (p : Law A) {N : ℕ} (hn : 0 < N) :
    tagPrice N ≤ N * overhead p N N := by
  have hp : 0 < (N:ℝ) := by positivity
  have h : 0 ≤ 2 * p.μ.real (tail p N) * symbol A :=
    mul_nonneg (by positivity) (symbol_nn A)
  unfold overhead
  rw [mul_add,mul_div_cancel₀ _ hp.ne']
  linarith only [mul_nonneg hp.le h]

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem shrinks (p : Law A) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, overhead p N N < ε := by
  have one := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have t := (small_labels.add one).add (tail_loss p)
  rw [zero_add,zero_add] at t
  filter_upwards [t.eventually (gt_mem_nhds pos),eventually_gt_atTop (0:ℕ)] with N small hn
  apply lt_of_le_of_lt _ small
  unfold overhead
  rw [add_div]
  exact add_le_add (add_le_add (div_le_div_of_nonneg_right (bound_tag N N hn le_rfl)
    (Nat.cast_nonneg _)) le_rfl) le_rfl

end CutOverlaps.History.Junction.Witness.Windows
end

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts Module
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows
open Scheme

universe u
variable {A : Type u} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

def deviation (p : Law A) (s t n L : ℕ) :=
  ∫ x, |count (window p s t n L) L x - share p s t| ∂p.μ

def budget (p : Law A) (n L : ℕ) (δ : ℝ) :=
  2*L*symbol A + 3 + (span n L : ℝ) *
    (3 * overhead p (span n L) (span n L) + δ * symbol A)

omit [MeasurableSingletonClass A] in
theorem overhead_nn (p : Law A) (N : ℕ) : 0 ≤ overhead p N N :=
  add_nonneg (div_nonneg (add_nonneg (tag_nn _) zero_le_one) (Nat.cast_nonneg _))
    (mul_nonneg (by positivity) (symbol_nn A))

def sample (d : Scheme p E) (s t n L : ℕ) (u : ℕ × ℕ → ℕ × ℕ) :=
  (∑ i ∈ pairs L, row d s t (length n L (u i))) / (L:ℝ)^2

theorem sample_sandwich (d : Scheme p E) (s t n : ℕ) {L : ℕ} (hl : 0 < L)
    (u : ℕ × ℕ → ℕ × ℕ) (hu : ∀ i ∈ pairs L, u i ∈ pairs L) :
    rowMean p.μ (window p s t n L ∘ u) L (table d (span n L) (span n L)) ≤
      sample d s t n L u + (2*(L:ℝ)*symbol A + tagPrice (span n L)) ∧
    sample d s t n L u ≤ rowMean p.μ (window p s t n L ∘ u) L (central d n L) + 2*(L:ℝ)*symbol A := by
  constructor
  · apply average_bounded hl
    intro i hi
    simpa only [add_assoc,Function.comp_apply] using (sandwich d s t n L (u i) (hu i hi)).1
  exact average_bounded hl fun i hi => (sandwich d s t n L (u i) (hu i hi)).2

/-- Any schedule of offset pairs, including the triangle and the diagonal. -/
theorem sample_bounds (d : Scheme p E) (s t n : ℕ) {L : ℕ} (hl : 0 < L)
    (u : ℕ × ℕ → ℕ × ℕ) (hu : ∀ i ∈ pairs L, u i ∈ pairs L)
    {ρ δ : ℝ} (s0 : 0 ≤ ρ) (s1 : ρ ≤ 1)
    (small : (∫ x, |count (window p s t n L ∘ u) L x - ρ| ∂p.μ) ≤ δ)
    (cap : δ ≤ 1) {m : ℕ} (bound : m ≤ span n L) :
    ρ * (m * d.rate) ≤ sample d s t n L u + budget p n L δ ∧
    sample d s t n L u ≤ ρ * d.free p.μ n + budget p n L δ := by
  let N := span n L
  have pos : 0 < N := by unfold N span; omega
  have le : n ≤ N := by unfold N span; omega
  have nn : 0 ≤ δ := le_trans (integral_nonneg fun _ => abs_nonneg _) small
  have nt := tag_nn N
  have ov := mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (overhead_nn p N)
  have estimate {I : Type u} [Fintype I] [Nonempty I] (X : Report (Path A) I) :
      |rowMean p.μ (window p s t n L ∘ u) L X - ρ * Report.H p.μ X| ≤
        δ * logSize I + 3 := by
    have one : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
    have cost : 0 ≤ logSize I := div_nonneg (Real.log_nonneg one) log_two_pos.le
    exact (mean_compare p.μ _ (fun i => window_m p s t n L (u i)) hl X s0 s1).trans
      (add_le_add (mul_le_mul_of_nonneg_right small cost) le_rfl)
  obtain ⟨full,short⟩ := sample_sandwich d s t n hl u hu
  unfold budget
  constructor
  · have a := (abs_le.mp (estimate (table d N N))).1
    have b := mul_le_mul_of_nonneg_left (log_table (A:=A) N N) nn
    have c := mul_le_mul_of_nonneg_left (table_lower d pos bound) s0
    have e := mul_le_mul_of_nonneg_right cap nt
    have f := mul_le_mul_of_nonneg_right s1 ov
    dsimp only [N] at *
    linarith only [a,b,c,e,f,full,tag_le p pos]
  have a := (abs_le.mp (estimate (central d n L))).2
  rw [log_word,central_entropy] at a
  have b := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by exact_mod_cast le : (n:ℝ) ≤ N) (symbol_nn A))
    nn
  dsimp only [N] at *
  linarith only [a,b,short,ov]

theorem window_bounds (d : Scheme p E) (s t n : ℕ) {L : ℕ} (hl : 0 < L)
    {δ : ℝ} (small : deviation p s t n L ≤ δ) (cap : δ ≤ 1) :
    share p s t * (n * d.rate) ≤ mean d s t n L + budget p n L δ ∧
    mean d s t n L ≤ share p s t * d.free p.μ n + budget p n L δ := by
  exact sample_bounds d s t n hl id (fun _ h => h)
    (mul_nonneg measureReal_nonneg measureReal_nonneg) (share_upper p s t)
    small cap (by unfold span; omega)

end CutOverlaps.History.Junction.Witness.Windows
end

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts Module
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows
open Scheme

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

variable {s t : ℕ}

omit [MeasurableSingletonClass A] in
/-- Along the indicated region the constant comparison errors are
small, even if the window length is held fixed. -/
theorem cheap_window (hs : s ∈ p.active) (ht : t ∈ p.active)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ (δ : ℝ) (K : ℕ), 0 < δ ∧ δ ≤ 1 ∧ 0 < K ∧
      ∀ L ≥ K, ∀ n : ℕ, (L:ℝ) ≤ δ*n →
        deviation p s t n L ≤ δ ∧ budget p n L δ < share p s t * n * ε := by
  have sym := symbol_nn A
  have sh := share_pos hs ht
  have hp : 0 < share p s t * ε / (5*symbol A+12) :=
    div_pos (mul_pos sh pos) (by positivity)
  obtain ⟨δ,pd,lt⟩ := exists_between (lt_min (by norm_num : (0:ℝ)<1) hp)
  have cap := (lt_min_iff.mp lt).1.le
  have small := (lt_div_iff₀ (by positivity : 0 < 5*symbol A+12)).mp (lt_min_iff.mp lt).2
  obtain ⟨K,hK⟩ := eventually_atTop.1
    (((coverage p s t pd).and (shrinks p pd)).and (eventually_gt_atTop (0:ℕ)))
  have pk : 0 < K := (hK K le_rfl).2
  refine ⟨δ,K,pd,cap,pk,?_⟩
  intro L le n width
  have h : (L:ℝ) ≤ n := width.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) cap)
  have pl : 0 < L := pk.trans_le le
  have pn : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) h
  refine ⟨((hK L le).1.1 n).le,?_⟩
  have scale : (1:ℝ) ≤ δ*n := le_trans (by exact_mod_cast pl : (1:ℝ) ≤ L) width
  have sn : (span n L : ℝ) ≤ 3*n := by
    unfold span
    push_cast
    linarith only [h]
  have van := (hK (span n L) (by unfold span; omega)).1.2
  have a : (span n L : ℝ) * (3 * overhead p (span n L) (span n L) + δ * symbol A)
      ≤ 3*n * (3*δ + δ * symbol A) :=
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left van.le (by norm_num : (0:ℝ) ≤ 3)) le_rfl)
      (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right sn (by positivity))
  have b := mul_le_mul_of_nonneg_right width sym
  unfold budget
  linarith only [a,b,scale,mul_lt_mul_of_pos_left small pn]

def reading (d : Scheme p E) (s t n L : ℕ) := mean d s t n L / (share p s t * n)

theorem uniform_rates (hs : s ∈ p.active) (ht : t ∈ p.active)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {ε : ℝ} (pos : 0 < ε) :
    ∃ (δ : ℝ) (K : ℕ), 0 < δ ∧ δ ≤ 1 ∧ 0 < K ∧
      ∀ L ≥ K, ∀ n : ℕ, (L:ℝ) ≤ δ*n → ∀ d : Scheme p E,
        d.rate < reading d s t n L + ε ∧
        reading d s t n L < d.free p.μ n / n + ε := by
  obtain ⟨δ,K,pd,cap,pk,event⟩ := cheap_window hs ht pos
  refine ⟨δ,K,pd,cap,pk,?_⟩
  intro L le n width d
  have pl := pk.trans_le le
  have pn : 0 < (n:ℝ) :=
    lt_of_lt_of_le (by positivity : 0 < (L:ℝ)) (width.trans
      (mul_le_of_le_one_left (Nat.cast_nonneg _) cap))
  obtain ⟨cov,b⟩ := event L le n width
  obtain ⟨low,high⟩ := window_bounds d s t n pl cov cap
  have pp := mul_pos (share_pos hs ht) pn
  unfold reading
  constructor
  · rw [←sub_lt_iff_lt_add,lt_div_iff₀ pp]
    linarith only [low,b]
  rw [div_lt_iff₀ pp,add_mul,←mul_assoc, mul_right_comm (_ / _),div_mul_cancel₀ _ pn.ne']
  linarith only [high,b]

end CutOverlaps.History.Junction.Witness.Windows
end

/-! A path-dependent deletion within a single endpoint row. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts Module
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows
open Scheme

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}

/-- Record an extra word only on the deleted part of this row. -/
theorem row_loss_exact (s t m : ℕ) (V W : Candidate p S) {B : Set (Path A)}
    (b : MeasurableSet B)
    (all : ∀ i ∈ available (n:=m) V ((edge p s t m)ᶜ ∪ B), hit W i) :
    row (S.scheme W) s t m ≤ row (S.scheme V) s t m +
      (p.μ.real (edge p s t m) + p.μ.real (edge p s t m ∩ B) * (m * symbol A)) := by
  unfold row weighted
  by_cases null : p.μ (edge p s t m) = 0
  · have zero : p.μ.real (edge p s t m) = 0 := by simp [measureReal_def,null]
    rw [zero,zero_mul,zero_mul,zero_add,zero_add]
    exact mul_nonneg measureReal_nonneg (mul_nonneg (Nat.cast_nonneg _) (symbol_nn A))
  let ν := ProbabilityTheory.cond p.μ (edge p s t m)
  haveI : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure null
  have ac : ν ≪ p.μ := ProbabilityTheory.cond_absolutelyContinuous
  have inside : ∀ᵐ x ∂ν, x ∈ edge p s t m :=
    ProbabilityTheory.ae_cond_of_forall_mem (edge_m p s t m) (fun _ h => h)
  have compare := matching V W m ((edge_m p s t m).compl.union b) all
  obtain ⟨i,price⟩ := erase_cost ν ((S.scheme W).representative m) b
  simp only [Word,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow,
    mul_div_assoc] at price
  obtain ⟨joint,sub⟩ := Report.combined (Report.uniform ν ((S.scheme V).representative m)).1 i
  have cost : Report.H ν ((S.scheme W).representative m) ≤
      Report.H ν ((S.scheme V).representative m) + (1 + ν.real B * (m * symbol A)) := by
    refine (Report.finer joint ?_).2.trans (sub.trans (add_le_add le_rfl price))
    filter_upwards [inside,ac.ae_le compare] with x hx h
    filter_upwards [inside,ac.ae_le h] with y hy same
    intro data
    have mask := congrArg Prod.snd data
    change (if y ∈ B then some ((S.scheme W).representative m y) else none) =
      (if x ∈ B then some ((S.scheme W).representative m x) else none) at mask
    by_cases a : y ∈ B <;> by_cases c : x ∈ B
    · simpa [a,c] using mask
    · simp [a,c] at mask
    · simp [a,c] at mask
    have eq : ends p m y = ends p m x :=
      Prod.ext (hy.1.trans hx.1.symm) (hy.2.trans hx.2.symm)
    exact same (fun h => h.elim (fun f => f hy) a) (fun h => h.elim (fun f => f hx) c)
      eq (congrArg Prod.fst data)
  have intersection : p.μ.real (edge p s t m) * ν.real B = p.μ.real (edge p s t m ∩ B) := by
    rw [mul_comm]
    unfold ν Measure.real
    rw [←ENNReal.toReal_mul,ProbabilityTheory.cond_mul_eq_inter (edge_m p s t m)]
  refine (mul_le_mul_of_nonneg_left cost measureReal_nonneg).trans ?_
  rw [mul_add,mul_add,mul_one,←mul_assoc _ (ν.real B),intersection]

theorem row_loss (s t m : ℕ) (V W : Candidate p S) {B : Set (Path A)}
    (b : MeasurableSet B)
    (all : ∀ i ∈ available (n:=m) V ((edge p s t m)ᶜ ∪ B), hit W i) :
    row (S.scheme W) s t m ≤ row (S.scheme V) s t m +
      (1 + p.μ.real (edge p s t m ∩ B) * (m * symbol A)) := by
  exact (row_loss_exact s t m V W b all).trans
    (add_le_add le_rfl (add_le_add measureReal_le_one le_rfl))

end CutOverlaps.History.Junction.Witness.Windows
end
