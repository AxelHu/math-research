import CutOverlaps.HistoryScanComplete
import CutOverlaps.PlaceSelectCollisionFinal

/-! A Gibbs bound on a new law with the same or smaller support. This permits deterministic selection from a finite random report. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled

namespace Choice

theorem supported_row {I : Type*} (t : Finset I) {w q : I → ℝ} {a b : ℝ}
    (hw : ∀ i ∈ t, 0 ≤ w i) (ha : ∑ i ∈ t, w i = a)
    (hq : ∀ i ∈ t, 0 ≤ q i) (support : ∀ i ∈ t, 0 < w i → 0 < q i) (hb : ∑ i ∈ t, q i = b) :
    ∑ i ∈ t, w i * (bits (w i) - bits a) ≤
      ∑ i ∈ t, w i * (bits (q i) - bits b) := by
  have h : 0 ≤ b := hb ▸ Finset.sum_nonneg hq
  have one : ∑ i ∈ t, (q i / b) ≤ 1 := by
    rw [←Finset.sum_div,hb]
    rcases h.eq_or_lt with rfl|p
    · simp
    rw [div_self p.ne']
  have pos : ∀ i ∈ t, 0 < w i → 0 < q i / b := by
    intro i hi pw
    have p := support i hi pw
    exact div_pos p (p.trans_le ((Finset.single_le_sum hq hi).trans_eq hb))
  refine (gibbs_row t hw ha (fun i hi => div_nonneg (hq i hi) h) one pos).trans_eq ?_
  refine Finset.sum_congr rfl fun i hi => ?_
  rcases (hw i hi).eq_or_lt with z|p
  · rw [←z,zero_mul,zero_mul]
  have v := support i hi p
  have u := v.trans_le ((Finset.single_le_sum hq hi).trans_eq hb)
  rw [bits,bits,bits,Real.log_div v.ne' u.ne']
  ring

variable {X : Type*} [MeasurableSpace X] [Fintype X] [MeasurableSingletonClass X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem predict (P Q : Cells X) (full : ∀ x, 0 < ν.real {x}) :
    entropy μ univ P Q ≤ ∫ x, score ν univ P Q x ∂μ := by
  rw [entropy,Q.integral_sum μ MeasurableSet.univ Integrable.of_finite,
    ←setIntegral_univ (μ := μ) (f := score ν univ P Q),
    Q.integral_sum μ MeasurableSet.univ Integrable.of_finite]
  refine Finset.sum_le_sum fun U hu => ?_
  rw [own_row μ P Q MeasurableSet.univ hu,univ_inter,
    P.integral_sum μ (Q.part_meas hu) Integrable.of_finite]
  have support (V : Set X) (_ : V ∈ P.parts) (pos : 0 < μ.real (U ∩ V)) :
      0 < ν.real (U ∩ V) := by
    have live : (U ∩ V).Nonempty := by
      by_contra! bad
      simp [bad] at pos
    obtain ⟨x,hx⟩ := live
    exact (full x).trans_le (measureReal_mono (singleton_subset_iff.mpr hx))
  refine (supported_row P.parts (fun _ _ => measureReal_nonneg) (P.mass_sum μ (Q.part_meas hu))
    (fun _ _ => measureReal_nonneg) support (P.mass_sum ν (Q.part_meas hu))).trans_eq ?_
  refine Finset.sum_congr rfl fun V hv => ?_
  obtain ⟨x,hx⟩ := Q.represented hu
  obtain ⟨y,hy⟩ := P.represented hv
  rw [←smul_eq_mul,←setIntegral_const]
  refine setIntegral_congr_fun ((Q.part_meas hu).inter (P.part_meas hv)) ?_
  intro a ha
  have qe : Q.atPoint a = U := by rw [←hx]; exact Q.stable (hx.symm ▸ ha.1)
  have pe : P.atPoint a = V := by rw [←hy]; exact P.stable (hy.symm ▸ ha.2)
  simp only [score,pointCost,Cells.pair,univ_inter,qe,pe]

end Choice

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! The exact components at every real precision. The integer bound for a split is used only inside the collision estimate. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

variable {A : Type*} [Fintype A] [Nonempty A] {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

open MobiusOverlaps.Cuts DistinctPressure DistinctPressure.Pressure
open scoped Pointwise

local notation "run" => RealMultipliers.word φ
open CollisionSum
variable {n m d l M : ℕ} {t u : ℝ}
omit [Fintype A] [Nonempty A]

namespace Target
variable {Y : Type*} [Fintype Y] (a : Target φ I M n Y)

def part (v : ℝ) (x : Y) : Y :=
  letI : CompactSpace I := isCompact_iff_compactSpace.mp a.compact
  letI := a.metric
  Scale.label (tolerance v / (M:ℝ)^n) x

theorem coarsen (le : t ≤ u) (x : Y) :
    a.part t x = a.part t (a.part u x) := by
  letI : CompactSpace I := isCompact_iff_compactSpace.mp a.compact
  letI := a.metric
  exact Scale.parent_label (div_le_div_of_nonneg_right
    (tolerance_anti le) (by positivity : 0 ≤ (M:ℝ)^n)) x

theorem close_part (live : 1 ≤ M) {x y : Y} (eq : a.part t x = a.part t y)
    (v : ℂ) (hv : v ∈ I) : dist (run (a.word x) v) (run (a.word y) v) ≤ tolerance t := by
  letI : CompactSpace I := isCompact_iff_compactSpace.mp a.compact
  letI := a.metric
  have pos : 0 < (M:ℝ)^n := pow_pos (Nat.cast_pos.mpr live) n
  have nonneg := div_nonneg (tolerance_pos t).le pos.le
  have le : dist (a.uniform x) (a.uniform y) ≤ tolerance t :=
    (Scale.label_diameter nonneg eq).trans
      ((mul_le_mul_of_nonneg_right (show (Fintype.card Y:ℝ) ≤ (M:ℝ)^n by
        exact_mod_cast a.card) nonneg).trans_eq (mul_div_cancel₀ _ pos.ne'))
  exact (ContinuousMap.dist_le (tolerance_pos t).le).mp le ⟨v,hv⟩

theorem split_part (live : 1 ≤ M) {x y : Y} (ne : a.part u x ≠ a.part u y) :
    ∃ v ∈ I, 2*period (⌈u⌉₊+M*n+1) < dist (run (a.word x) v) (run (a.word y) v) := by
  letI : CompactSpace I := isCompact_iff_compactSpace.mp a.compact
  letI := a.metric
  have lower : 2*period (⌈u⌉₊+M*n+1) ≤ tolerance u/(M:ℝ)^n := by
    have h := CutOverlaps.History.Trial.GuardPower.fine (n := n) (p := M) (y := u)
      (show 1 ≤ (M:ℝ) by exact_mod_cast live) (le_refl (M:ℝ))
    rw [CutOverlaps.History.Trial.GuardPower.index] at h
    simpa only [div_eq_inv_mul,period] using h
  by_contra! small
  apply ne
  apply Scale.close_label
  change dist (a.uniform x) (a.uniform y) ≤ _
  exact (ContinuousMap.dist_le ((mul_nonneg (by norm_num : (0:ℝ)≤2)
    (period_pos _).le).trans lower)).mpr (fun v => (small v v.property).trans lower)

end Target

end CutOverlaps.History.Sets.Shield
end

/-! Select one allowed report of minimum pointwise conditional information on each record fibre. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled

/-- A finite random report may carry auxiliary randomness after the
record is given. The extra sample space is its joint positive support. -/
structure Randomized {R : Type} [MeasurableSpace R] (μ : Measure R) where
  X : Type
  [space : MeasurableSpace X]
  [atoms : MeasurableSingletonClass X]
  [finite : Fintype X]
  [live : Nonempty X]
  ν : Measure X
  [prob : IsProbabilityMeasure ν]
  full : ∀ x, 0 < ν.real {x}
  record : X → R
  law : MeasurePreserving record ν μ
  report : X → ℕ

attribute [instance] Randomized.space Randomized.atoms Randomized.finite Randomized.live
  Randomized.prob

namespace Randomized

variable {R Z : Type} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {μ : Measure R} [IsProbabilityMeasure μ] (p : Randomized μ)
    (L : R → Z)

def budget := entropy p.ν univ (Dictionary.label p.report) (Dictionary.label (L ∘ p.record))

def fee := score p.ν univ (Dictionary.label p.report) (Dictionary.label (L ∘ p.record))

omit [Fintype R] [MeasurableSingletonClass R] [IsProbabilityMeasure μ] in
theorem pick : ∃ e : R → p.X, ∀ x, p.record (e (p.record x)) = p.record x ∧
    p.fee L (e (p.record x)) ≤ p.fee L x := by
  have one (r : R) : ∃ y, ∀ x, p.record x = r →
      p.record y = r ∧ p.fee L y ≤ p.fee L x := by
    let U := {x | p.record x = r}
    by_cases h : U.Nonempty
    · obtain ⟨x,hx,small⟩ := U.exists_min_image (p.fee L) U.toFinite h
      exact ⟨x,fun y hy => ⟨hx,small y hy⟩⟩
    exact ⟨Classical.choice p.live,fun x hx => (h ⟨x,hx⟩).elim⟩
  choose e he using one
  exact ⟨e,fun x => he _ x rfl⟩

omit [Fintype R] [MeasurableSingletonClass R] [IsProbabilityMeasure μ] in
theorem choose_price (e : R → p.X) (same : ∀ x, p.record (e (p.record x)) = p.record x)
    (less : ∀ x, p.fee L (e (p.record x)) ≤ p.fee L x) :
    entropy p.ν univ (Dictionary.label (p.report ∘ e ∘ p.record))
      (Dictionary.label (L ∘ p.record)) ≤ p.budget L := by
  let f := e ∘ p.record
  let P := Dictionary.label p.report
  let Q := Dictionary.label (L ∘ p.record)
  have mf : Measurable f := measurable_of_finite _
  have eq : Q.read mf = Q := by
    refine Cells.ext fun x => ?_
    ext y
    change L (p.record (e (p.record y))) = L (p.record (e (p.record x))) ↔ _
    rw [same,same]
    rfl
  have h := read_entropy mf p.ν P Q
  rw [eq] at h
  refine h.le.trans ((Choice.predict (p.ν.map f) p.ν P Q p.full).trans ?_)
  rw [integral_map mf.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
  unfold budget entropy
  rw [setIntegral_univ]
  exact integral_mono Integrable.of_finite Integrable.of_finite less

end Randomized

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! Round exponents only for analytic estimates. The two component partitions in the entropy calculation stay at their exact real scales. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

variable {A : Type*} {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

open MobiusOverlaps.Cuts DistinctPressure DistinctPressure.Pressure
open scoped Pointwise

local notation "run" => RealMultipliers.word φ
open CollisionSum
variable {n m d l M : ℕ} {t u : ℝ}

def requested (C m n : ℕ) (u : ℝ) := tolerance (2*C*(m+1:ℝ)^2*(u+n+1))

theorem start_coarse {C : ℕ} (early : 2*(C:ℝ)*m ≤ t) : C*m ≤ ⌊t⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_mul]
  linarith only [early,mul_nonneg (Nat.cast_nonneg (α:=ℝ) C) (Nat.cast_nonneg (α:=ℝ) m)]

theorem finish_fine {C : ℕ} (n : ℕ) (early : 2*(C:ℝ)*m ≤ t) (late : t ≤ u) :
    requested C m n u ≤ period (C*(m+1)^2*(⌈u⌉₊+n+1)) := by
  have pt : 0 ≤ t := (by positivity : (0:ℝ) ≤ 2*C*m).trans early
  have pu := pt.trans late
  apply tolerance_anti
  push_cast
  have gap : (⌈u⌉₊:ℝ)+n+1 ≤ 2*(u+n+1) := by
    linarith only [Nat.ceil_lt_add_one pu,pu,Nat.cast_nonneg (α:=ℝ) n]
  exact (mul_le_mul_of_nonneg_left gap (by positivity : 0 ≤ (C:ℝ)*(m+1:ℝ)^2)).trans_eq
    (by ring)

variable [Nonempty A]
variable {r : Context φ I} (z : r.Reserve) {b : ℕ}
    {X : Type*} [Fintype X] (a : Target φ I M n X)
    {B : Type*}

structure Precise (h : Pattern z.S d l) (report : Fill z d l → Row X d → B)
    (m : ℕ) (t u : ℝ) : Prop where
  cap : ∀ x w, (h.product (a.row x) w).length ≤ m
  final : ∀ x y, (∀ i, a.part t (y i) = a.part t (x i)) →
    ∀ w, report w y = report w x → ∀ v ∈ I,
      dist (run (h.product (a.row x) w) v) (run (h.product (a.row y) w) v)
        ≤ requested (size z M) m n u

theorem collisions_real (live : 1 ≤ M) (hd : 0 < d)
    (early : 2*(size z M:ℝ)*m ≤ t) (late : t ≤ u)
    {h : Pattern z.S d l} {report : Fill z d l → Row X d → B}
    (ok : Precise z a h report m t u)
    (x y : Row X d) (same : ∀ i, a.part t (y i) = a.part t (x i)) :
    collision (weights z d l) report x y ≤
      (2*z.factor^l)^hamming (fun i => a.part u (x i)) (fun i => a.part u (y i)) := by
  have positive (i : Fin d) : 0 < (a.row x i).length := by rw [Target.row,a.len]; exact a.positive
  have total : d ≤ m :=
    (length_bound h (a.row x) (Classical.arbitrary _) positive).trans (ok.cap _ _)
  have early' := start_coarse early
  have pt : 0 ≤ t := (by positivity : 0 ≤ 2*(size z M:ℝ)*m).trans early
  have late' : ⌊t⌋₊ ≤ ⌈u⌉₊ := Nat.cast_le.mp
    ((Nat.floor_le pt).trans (late.trans (Nat.le_ceil u)))
  have full := Pattern.witness z h (a.row x) (a.row y) x y (a.part u) report
    (period_pos ⌊t⌋₊).le (Nat.succ_pos (⌈u⌉₊+M*n)) (ok.cap x) (ok.cap y)
    (fun i => (a.len _).trans (a.len _).symm)
    (fun i v hv => (a.close_part live (same i).symm v hv).trans
      (tolerance_anti (Nat.floor_le pt))) (room z early' (hd.trans_le total) total)
    (fun _ ne => a.split_part live ne)
    (fun w he v hv => (ok.final x y same w he v hv).trans
      ((finish_fine n early late).trans (History.Jet.anti (finish_budget z early' late' n))))
  exact collision_of_guardWitness (weight_nn z)
    (pow_nonneg z.positive l) (pow_le_one₀ z.positive z.decay.le) full

theorem single_real [Nonempty X] (live : 1 ≤ M) (hn : 0 < n)
    (long : Enough z M b) (slots : b*n ≤ l) (hd : 0 < d)
    (early : 2*(size z M:ℝ)*m ≤ t) (late : t ≤ u)
    {h : Pattern z.S d l} {report : Fill z d l → Row X d → B}
    (ok : Precise z a h report m t u)
    {p : X → ℝ} (hp : ∀ x, 0 < p x) (ht : ∑ x, p x = 1) :
    CollisionSum.entropy p (a.part u) - CollisionSum.entropy p (a.part t) ≤
      reported (wordLaw p d) (weights z d l) (fun x i => a.part t (x i)) report / d +
      ((occupied (a.part u):ℝ) - occupied (a.part t)) * slack M n := by
  have nn := reported_nonneg (wordLaw_pos hp d) (weight_nn (d := d) (l := l) z)
    (fun x i => a.part t (x i)) report
  have pos : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have err := charge_small z live long hn slots a.card
  apply refinement_charge p (a.coarsen late) (div_nonneg nn pos.le) (slack_nonneg M n)
  have raw := row_entropy hp ht (weight_nn z) (weight_total z d l) (a.part t) (a.part u) report
    (mul_nonneg (by norm_num : (0:ℝ)≤2) (pow_nonneg z.positive l))
    (collisions_real z a live hd early late ok)
  apply le_of_mul_le_mul_left _ pos
  rw [mul_add,mul_div_cancel₀ _ pos.ne']
  exact raw.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left err pos.le))

end CutOverlaps.History.Sets.Shield
end

/-! A deterministic finite report has no greater conditional cost. The selection preserves the fibre constraint even if zero-probability records are retained. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled

namespace Randomized

variable {R Z : Type} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    {μ : Measure R} [IsProbabilityMeasure μ] (p : Randomized μ) (L : R → Z)

/-- Distinct dummy values on absent records prevent any new collisions there. -/
def tag (e : R → p.X) (r : R) :=
  if r ∈ range p.record then 2*p.report (e r) else 2*((Fintype.equivFin R) r).val + 1

omit [MeasurableSingletonClass R] [IsProbabilityMeasure μ] in
theorem tag_eq (e : R → p.X) (x : p.X) :
    p.tag e (p.record x) = 2*p.report (e (p.record x)) := by
  rw [tag,if_pos (Set.mem_range_self x)]

omit [MeasurableSingletonClass R] [IsProbabilityMeasure μ] in
theorem agree (e : R → p.X) (same : ∀ x, p.record (e (p.record x)) = p.record x)
    {a b : R} (h : p.tag e a = p.tag e b) :
    a = b ∨ ∃ x y, p.record x = a ∧ p.record y = b ∧ p.report x = p.report y := by
  unfold tag at h
  split_ifs at h with ha hb hb
  · right
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    exact ⟨_,_,same x,same y,by omega⟩
  · omega
  · omega
  left
  exact (Fintype.equivFin R).injective (Fin.ext (by omega))

omit [IsProbabilityMeasure μ] in
theorem select : ∃ P : R → ℕ, (∀ a b, P a = P b →
      a = b ∨ ∃ x y, p.record x = a ∧ p.record y = b ∧ p.report x = p.report y) ∧
    entropy μ univ (Dictionary.label P) (Dictionary.label L) ≤ p.budget L := by
  obtain ⟨e,he⟩ := p.pick L
  refine ⟨p.tag e,fun _ _ h => p.agree e (fun x => (he x).1) h,?_⟩
  have transfer := read_entropy p.law.measurable p.ν (Dictionary.label (p.tag e)) (Dictionary.label L)
  rw [p.law.map_eq] at transfer
  rw [←transfer]
  have eq : (Dictionary.label (p.tag e)).read p.law.measurable =
      Dictionary.label (p.report ∘ e ∘ p.record) := by
    refine Cells.ext fun x => ?_
    ext y
    change p.tag e (p.record y) = p.tag e (p.record x) ↔
      p.report (e (p.record y)) = p.report (e (p.record x))
    rw [p.tag_eq,p.tag_eq]
    omega
  rw [eq]
  exact p.choose_price L e (fun x => (he x).1) (fun x => (he x).2)

end Randomized

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! Average over independent templates, keeping the true real component counts. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

variable {A : Type*} {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

open MobiusOverlaps.Cuts DistinctPressure DistinctPressure.Pressure
open scoped Pointwise

local notation "run" => RealMultipliers.word φ
open CollisionSum
variable {n m d l M : ℕ} {t u : ℝ}

variable [Nonempty A]
variable {r : Context φ I} (z : r.Reserve) {b : ℕ}
    {X : Type*} [Fintype X] (a : Target φ I M n X)
    {B : Type*}

theorem templates_real [Nonempty X] {G J : Type*} [Fintype G] [Fintype J]
    (live : 1 ≤ M) (hn : 0 < n)
    (long : Enough z M b) (slots : b*n ≤ l) (hd : 0 < d)
    (early : 2*(size z M:ℝ)*m ≤ t) (late : t ≤ u)
    (h : G → Pattern z.S d l) (e : G × Fill z d l ≃ J)
    (report : J → Row X d → B)
    {q : G → ℝ} (hq : ∀ g, 0 ≤ q g) (total : ∑ g, q g = 1)
    {P : J → ℝ} (law : ∀ g w, P (e (g,w)) = q g * weights z d l w)
    (ok : ∀ g, 0 < q g → Precise z a (h g) (fun w => report (e (g,w))) m t u)
    {p : X → ℝ} (hp : ∀ x, 0 < p x) (ht : ∑ x, p x = 1) :
    conditional p (a.part t) (a.part u) ≤
      reported (wordLaw p d) P (fun x i => a.part t (x i)) report / d +
      ((occupied (a.part u):ℝ) - occupied (a.part t)) * slack M n := by
  let c := fun x : Row X d => fun i => a.part t (x i)
  let rate (g : G) := reported (wordLaw p d) (weights z d l) c (fun w => report (e (g,w)))
  let cost := ((occupied (a.part u):ℝ) - occupied (a.part t)) * slack M n
  have product : reported (wordLaw p d) P c report = ∑ g, q g * rate g := by
    rw [reported,←e.sum_comp,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [law,rate,reported,Finset.mul_sum,mul_assoc]
  have nested : ∀ x y, a.part u y = a.part u x → a.part t y = a.part t x := by
    intro x y he
    rw [a.coarsen late y,a.coarsen late x,he]
  rw [conditional_of_refinement p _ _ nested,product]
  let score := CollisionSum.entropy p (a.part u) - CollisionSum.entropy p (a.part t)
  have each (g : G) : q g * score ≤ q g * (rate g / d + cost) := by
    rcases (hq g).eq_or_lt with eq|pos
    · rw [←eq,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left
      (single_real z a live hn long slots hd early late (ok g pos) hp ht) pos.le
  have avg := Finset.sum_le_sum (s := Finset.univ) (fun g _ => each g)
  simp only [mul_add,←mul_div_assoc,Finset.sum_add_distrib,←Finset.sum_div,←Finset.sum_mul,
    total,one_mul] at avg
  exact avg

end CutOverlaps.History.Sets.Shield
end

/-! Separated and crowded targets with a single plan and exact real precision parameters. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

variable {A : Type*} {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

open MobiusOverlaps.Cuts DistinctPressure DistinctPressure.Pressure
open scoped Pointwise

local notation "run" => RealMultipliers.word φ
open CollisionSum
variable {n m d l M : ℕ} {t u : ℝ}

variable {C : ℕ} {X : Type*} [Fintype X] (a : Target φ I M n X)

theorem Separated.exact_real (sep : Separated φ I C)
    (live : 1 ≤ M) (late : (C:ℝ)*a.length ≤ t) : Function.Injective (a.part t) := by
  intro x y same
  apply a.unique
  apply sep _ _ (by rw [a.len]; exact a.positive) (by rw [a.len,a.len])
  intro z hz
  rw [a.len]
  refine (a.close_part live same z hz).trans (tolerance_anti ?_)
  simpa only [Nat.cast_mul] using late

theorem Separated.free_real (sep : Separated φ I C)
    (live : 1 ≤ M) (late : (C:ℝ)*a.length ≤ t) (p : X → ℝ) (u : ℝ) :
    conditional p (a.part t) (a.part u) = 0 := by
  have inj := sep.exact_real a live late
  unfold conditional
  exact sub_eq_zero.mpr (entropy_same p (fun x y =>
    ⟨fun h => congrArg Prod.fst h,fun h => congrArg (fun v => (a.part t v,a.part u v)) (inj h)⟩))

namespace Plan
variable (W : Plan φ I M) {B : Type*}

structure Captures (h : Pattern W.S d l) (report : W.Choices d l → Row X d → B)
    (m : ℕ) (t u : ℝ) : Prop where
  cap : ∀ x v, (h.product (a.row x) v).length ≤ m
  final : ∀ x y, (∀ i, a.part t (y i) = a.part t (x i)) →
    ∀ v, report v y = report v x → ∀ s ∈ I,
      dist (run (h.product (a.row x) v) s) (run (h.product (a.row y) v) s)
        ≤ requested W.C m n u

theorem length_real [Nonempty X] (hd : 0 < d)
    {h : Pattern W.S d l} {report : W.Choices d l → Row X d → B}
    (v : W.Captures a h report m t u) : a.length ≤ m := by
  let x := Classical.arbitrary (Row X d)
  let r := Classical.arbitrary (W.Choices d l)
  let i : Fin d := ⟨0,hd⟩
  have cap := v.cap x r
  rw [h.factor _ _ i,Pattern.endAt,Pattern.sent,List.length_append,List.length_append,
    List.length_append,Target.row,a.len] at cap
  omega

variable [Nonempty A]
theorem estimate_real [Nonempty X] {G J : Type*} [Fintype G] [Fintype J]
    (live : 1 ≤ M) (hn : 0 < n) (slots : W.b*n ≤ l) (hd : 0 < d)
    (early : 2*(W.C:ℝ)*m ≤ t) (late : t ≤ u)
    (h : G → Pattern W.S d l) (e : G × W.Choices d l ≃ J)
    (report : J → Row X d → B)
    {q : G → ℝ} (hq : ∀ g, 0 ≤ q g) (total : ∑ g, q g = 1)
    {P : J → ℝ} (law : ∀ g w, P (e (g,w)) = q g * W.mass d l w)
    (ok : ∀ g, 0 < q g → W.Captures a (h g) (fun w => report (e (g,w))) m t u)
    {p : X → ℝ} (hp : ∀ x, 0 < p x) (ht : ∑ x, p x = 1) :
    conditional p (a.part t) (a.part u) ≤
      reported (wordLaw p d) P (fun x i => a.part t (x i)) report / d +
      ((occupied (a.part u):ℝ) - occupied (a.part t)) * slack M n := by
  by_cases sep : Separated φ I W.C
  · obtain ⟨g,hg⟩ : ∃ g, 0 < q g := by
      by_contra! no
      have zero := Finset.sum_nonpos (s := Finset.univ) (fun g _ => no g)
      exact one_pos.not_ge (total ▸ zero)
    have len := W.length_real a hd (ok g hg)
    have cap : (W.C:ℝ)*a.length ≤ t :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr len) (Nat.cast_nonneg _)).trans
        (by linarith only [early,show 0 ≤ (W.C:ℝ)*m by positivity])
    rw [sep.free_real a live cap p u]
    have nonneg (j : J) : 0 ≤ P j := by
      obtain ⟨⟨g,w⟩,rfl⟩ := e.surjective j
      rw [law]
      simp only [Plan.mass,wordLaw,Line.Iid.weight]
      exact mul_nonneg (hq g) (Finset.prod_nonneg fun _ _ =>
        Finset.prod_nonneg fun _ _ => MeasureTheory.measureReal_nonneg)
    have rep := reported_nonneg (wordLaw_pos hp d) nonneg
      (fun x i => a.part t (x i)) report
    have card := (occupied_step (a.coarsen late)).1
    exact add_nonneg (div_nonneg rep (Nat.cast_nonneg _))
      (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast card)) (slack_nonneg M n))
  obtain ⟨S,C,b,scale,many,reason⟩ := W
  obtain ⟨r,z,rfl,rfl,long⟩ := reason.resolve_left sep
  apply templates_real z a live hn long slots hd early late h e report hq total law _ hp ht
  intro g hg
  exact ⟨(ok g hg).cap,(ok g hg).final⟩

end Plan

end CutOverlaps.History.Sets.Shield
end

/-! The finite probability-space collision estimate at arbitrary real scales. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

variable {A : Type*} {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

open MobiusOverlaps.Cuts DistinctPressure DistinctPressure.Pressure
open scoped Pointwise

local notation "run" => RealMultipliers.word φ
open CollisionSum
variable {n m d l M : ℕ} {t u : ℝ}

variable [Nonempty A]
variable {X : Type*} [Fintype X] {B : Type*}

namespace Plan
variable (W : Plan φ I M) (a : Target φ I M n X)

open MeasureTheory Dictionary
open DistinctPressure.PacketGain (productMass reported_eq)

theorem actual_real {T Y : Type*}
    [MeasurableSpace T] [MeasurableSingletonClass T] [Fintype T]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y] [Nonempty X] {G J : Type*} [Fintype G] [Fintype J]
    (live : 1 ≤ M) (hn : 0 < n) (slots : W.b*n ≤ l) (hd : 0 < d)
    (early : 2*(W.C:ℝ)*m ≤ t) (late : t ≤ u)
    (h : G → Pattern W.S d l) (e : G × W.Choices d l ≃ J)
    (report : J → Row X d → B)
    {q : G → ℝ} (hq : ∀ g, 0 ≤ q g) (total : ∑ g, q g = 1)
    {P : J → ℝ} (law : ∀ g w, P (e (g,w)) = q g * W.mass d l w)
    (ok : ∀ g, 0 < q g → W.Captures a (h g) (fun w => report (e (g,w))) m t u)
    {p : X → ℝ} (hp : ∀ x, 0 < p x) (ht : ∑ x, p x = 1)
    (μ : Measure T) [IsProbabilityMeasure μ] (f : T → X)
    (base : ∀ x, μ.real (f ⁻¹' {x}) = p x)
    (ν : Measure Y) [IsProbabilityMeasure ν] (draw : Y → J × Row X d)
    (joint : ∀ y, ν.real (draw ⁻¹' {y}) = P y.1 * wordLaw p d y.2) :
    Cells.entropy μ univ (label (a.part u ∘ f)) (label (a.part t ∘ f)) ≤
      Cells.entropy ν univ (label ((fun x => report x.1 x.2) ∘ draw))
        (label ((fun x => (x.1,fun j => a.part t (x.2 j))) ∘ draw)) / d +
      ((occupied (a.part u):ℝ) - occupied (a.part t)) * slack M n := by
  rw [conditional_price μ f base,conditional_price ν draw (mass := productMass P (wordLaw p d)) joint,
    reported_eq P _ (wordLaw_pos hp d) (fun y j => a.part t (y j)) report]
  exact W.estimate_real a live hn slots hd early late h e report hq total law ok hp ht

end Plan

end CutOverlaps.History.Sets.Shield
end

/-! Proposition 5.3.1 for arbitrary finite random reports on the joint support. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

variable {A : Type*} {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

open MobiusOverlaps.Cuts DistinctPressure DistinctPressure.Pressure
open scoped Pointwise

local notation "run" => RealMultipliers.word φ
open CollisionSum
variable {n m d l M : ℕ} {t u : ℝ}

variable [Nonempty A] {X : Type} [Fintype X] [Nonempty X]

namespace Plan
variable (W : Plan φ I M) (a : Target φ I M n X)

open MeasureTheory Dictionary
open CutOverlaps.History.Sets.Scan.Sampled (Randomized)

/-- Conditional on the filled template and all coarse labels, the
diameter requirement need only hold on compatible observations.
The observations may carry further finite randomness. -/
theorem guard {T Y G J : Type}
    [MeasurableSpace T] [MeasurableSingletonClass T] [Fintype T]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y] [Nonempty Y]
    [Fintype G] [Fintype J]
    (live : 1 ≤ M) (hn : 0 < n) (slots : W.b*n ≤ l) (hd : 0 < d)
    (early : 2*(W.C:ℝ)*m ≤ t) (late : t ≤ u)
    (h : G → Pattern W.S d l) (e : G × W.Choices d l ≃ J)
    {q : G → ℝ} (hq : ∀ g, 0 ≤ q g) (total : ∑ g, q g = 1)
    {P : J → ℝ} (law : ∀ g w, P (e (g,w)) = q g * W.mass d l w)
    {p : X → ℝ} (hp : ∀ x, 0 < p x) (ht : ∑ x, p x = 1)
    (μ : Measure T) [IsProbabilityMeasure μ] (f : T → X)
    (base : ∀ x, μ.real (f ⁻¹' {x}) = p x)
    (ν : Measure Y) [IsProbabilityMeasure ν] (full : ∀ y, 0 < ν.real {y})
    (draw : Y → J × Row X d) (joint : ∀ y, ν.real (draw ⁻¹' {y}) = P y.1 * wordLaw p d y.2)
    (Z : Y → ℕ)
    (cap : ∀ g, 0 < q g → ∀ x v, ((h g).product (a.row x) v).length ≤ m)
    (acc : ∀ g, 0 < q g → ∀ x y, (∀ i, a.part t (y i) = a.part t (x i)) →
      ∀ v s r, draw s = (e (g,v),y) → draw r = (e (g,v),x) → Z s = Z r →
        ∀ w ∈ I, dist (run ((h g).product (a.row x) v) w) (run ((h g).product (a.row y) v) w)
          ≤ requested W.C m n u) :
    Cells.entropy μ univ (label (a.part u ∘ f)) (label (a.part t ∘ f)) ≤
      Cells.entropy ν univ (label Z)
        (label ((fun x => (x.1,fun j => a.part t (x.2 j))) ∘ draw)) / d +
      ((occupied (a.part u):ℝ) - occupied (a.part t)) * slack M n := by
  letI : MeasurableSpace (J × Row X d) := ⊤
  letI : MeasurableSingletonClass (J × Row X d) := ⟨fun _ => trivial⟩
  have meas : Measurable draw := measurable_of_finite _
  let L := fun z : J × Row X d => (z.1,fun j => a.part t (z.2 j))
  let Y₀ : Randomized (ν.map draw) :=
    { X := Y, ν := ν, full := full, record := draw, law := ⟨meas,rfl⟩, report := Z }
  obtain ⟨Q,agree,charge⟩ := Y₀.select L
  let labelQ := fun j x => Q (j,x)
  have valid (g) (hg : 0 < q g) :
      W.Captures a (h g) (fun w => labelQ (e (g,w))) m t u := by
    refine ⟨cap g hg,?_⟩
    intro x y same v eq w hw
    rcases agree (e (g,v),y) (e (g,v),x) eq with he | ⟨s,r,hs,hr,close⟩
    · have yx := congrArg Prod.snd he
      change y = x at yx
      rw [yx,dist_self]
      exact (tolerance_pos _).le
    exact acc g hg x y same v s r hs hr close w hw
  refine (W.actual_real a live hn slots hd early late h e labelQ hq total law valid
    hp ht μ f base ν draw joint).trans (add_le_add
      (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) le_rfl)
  exact (Cells.read_entropy meas ν (label Q) (label L)).le.trans charge

end Plan

end CutOverlaps.History.Sets.Shield
end
