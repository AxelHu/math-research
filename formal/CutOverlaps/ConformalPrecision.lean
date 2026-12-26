import CutOverlaps.BuildTree
import CutOverlaps.ConformalObservation
import CutOverlaps.GridErrors
import CutOverlaps.OrientCut
import CutOverlaps.RotationLevels

/-! The entire initial report costs only logarithmically many bits once the endpoint is known. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz
open Components Phase
namespace Core
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω K : Set E} {f : A → Lift E} {o : E} {N : ℕ}
variable [FiniteDimensional ℝ E] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace E] [BorelSpace E] {q : Core Ω f}
    (ho : o ∈ Ω)
variable [Nonempty A] [Nontrivial E] {T : Finset (UnitVector E)}
  (fine : resolves T) {J : Type*} (v : J → Path A)

open Angles Cells

omit [Nontrivial E] in
include fine in
theorem positions_cost [Fintype J] (late : q.Late N) (p : Process A)
    (n b C : ℕ) (cap : ∀ x, level f o n x ≤ b)
    (near : ∀ y j i, |(q.readings ho N T).value y i -
      (q.readings ho N T).value (insertTail n y (v j)) i| ≤ C * period (level f o n y)) :
    (q.source ho).alone p (q.positions ho N T v n 0) ≤
      bits (1/(((b+1)*boxes (J × (Short A N × ↥T)) C : ℕ):ℝ)) := by
  let K := range (point f o)
  letI := q.compact_model (K := K) rfl ho N
  have e := tag_lists (q.readings ho N T) v (level f o n) n (level_depends _ _ _) b C cap near
  have price := e.price p.law (by unfold boxes; positivity) MeasurableSet.univ
  rw [probReal_univ,one_mul] at price
  let s := view ho (K := K) rfl late (q.range_forward ho) fine
  let ms := view_m ho (K := K) rfl late (q.range_forward ho) fine
  obtain ⟨V,h⟩ := s.grid_reading ms 0 b
  rw [←same_alone ho (K := K) rfl late (q.range_forward ho) fine]
  refine ((s.observed ms).alone_read p _ V).trans ?_
  rw [h]
  exact price

theorem tag_price (b B : ℕ) (pos : 0 < B) (n : ℕ) :
    bits (1/(((n*b+1)*B:ℕ):ℝ)) ≤
      Real.log (n+1) / Real.log 2 + Real.log (((b:ℝ)+1)*B)/Real.log 2 := by
  push_cast
  rw [bits,one_div,Real.log_inv,neg_neg,←add_div,←Real.log_mul (by positivity) (by positivity)]
  apply div_le_div_of_nonneg_right _ log_two_pos.le
  apply Real.log_le_log (by positivity)
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  nlinarith [(Nat.cast_nonneg (α := ℝ) n),Nat.cast_nonneg (α := ℝ) b]

theorem initial_hidden [Fintype J] (late : q.Late N) (p : Process A) (fine : resolves T) :
    Tendsto (fun n : ℕ => (q.source ho).alone p (q.positions ho N T v n 0) / n)
      atTop (𝓝 0) := by
  obtain ⟨b,cap⟩ := q.level_cap ho
  obtain ⟨C,large⟩ := exists_nat_gt (q.c.constant * (q.radiusFactor * max 1 q.c.constant))
  let B := boxes (J × (Short A N × ↥T)) C
  have pos : 0 < B := by unfold B boxes; positivity
  let e := Real.log (((b:ℝ)+1)*B)/Real.log 2
  have high := (Dictionary.Similarity.negligible 1).add
    ((tendsto_const_nhds (x := e)).div_atTop tendsto_natCast_atTop_atTop)
  simp only [one_mul,zero_add] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds high
    (fun n => div_nonneg ((q.source ho).alone_nonneg p _) (Nat.cast_nonneg _)) ?_
  intro n
  dsimp
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans (q.positions_cost ho fine v late p n _ C (cap n) ?_) (tag_price b B pos n)
  intro y j i
  refine (q.grid_coordinate ho N T y _ i).trans ?_
  refine (mul_le_mul_of_nonneg_left (q.close_position ho n y (v j)) q.c.constant_pos.le).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right large.le (period_pos _).le

end Core
end CutOverlaps.Lorentz
end

/-! The true source and every bounded tree of cuts share the same small-information conclusion. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz
open Components Phase
namespace Core
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω K : Set E} {f : A → Lift E} {o : E} {N : ℕ}
variable [FiniteDimensional ℝ E] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace E] [BorelSpace E] {q : Core Ω f}
    (ho : o ∈ Ω) (eq : K = range (point f o))
variable [Nonempty A] [Nontrivial E] (late : q.Late N) (h : ∀ i, (f i).forward K)
    {T : Finset (UnitVector E)} (fine : resolves T) (p : Process A)

open Step Cells

def visible (Y : Observation (Path A) E) (n m : ℕ) (O : Cells (Path A)) : Prop :=
  ∃ V, ∃ H, ∃ mH : MeasurableSet H,
    (((Grid.moved (words A m) n).pair (Y.read V)).pair (flag H mH)).refines O

theorem continuation_price (B k : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ B*n, ∀ ν, Woven p k ν →
      ∀ R O : Cells (Path A), (words A n).refines R → accurate f o n R (r^n) →
      visible (q.source ho) n m O → cmi ν (words A n) O R ≤ ε*n := by
  obtain ⟨r,hr,s,cost⟩ := q.continuation ho p B
  refine ⟨r,hr,s,?_⟩
  intro ε live
  obtain ⟨δ,d,cut⟩ := Woven.transfer p k live
  filter_upwards [cost δ d,cut] with n all bound
  rintro m le ν h R O seen ok ⟨V,read⟩
  exact bound ν h R _ O read (all m le R seen ok V)

theorem local_price (k m : ℕ) (C : ℝ) {ε : ℝ} (live : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ν, Woven p k ν →
      ∀ R O : Cells (Path A), (words A n).refines R → locates f o C n R →
      visible (q.source ho) n m O → cmi ν (words A n) O R ≤ ε*n := by
  obtain ⟨δ,d,cut⟩ := Woven.transfer p k live
  have len := Signal.line (half_lt_self d) (entropyOf p (words A m))
  filter_upwards [q.uniform_remainder ho p C (half_pos d),len,cut] with n all le bound
  rintro ν h R O seen near ⟨V,read⟩
  apply bound ν h R _ O read
  let J := Grid.moved (words A m) n
  have cap : entropyOf p J = entropyOf p (words A m) := entropy_shift p _ n
  have t := Dictionary.MetricCode.point_remaining p (q.source ho) seen V
  have u := all R near
  unfold Observation.remainder Observation.pointInfo at u
  have first : cmi p.law (words A n) ((q.source ho).read V) R ≤ δ/2*n := t.trans u
  have second := (cmi_le_entropy p.law J (words A n) (R.pair ((q.source ho).read V))).trans
    (conditional_le p _ _)
  rw [Cells.pair_comm,cmi_chain,cmi_symm p.law (words A n) J]
  exact (add_le_add first (second.trans_eq cap)).trans le

end Core
end CutOverlaps.Lorentz
end

/-! Any fixed number of additional sample digits costs a bounded number of bits. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz
open Components Phase
namespace Core
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω K : Set E} {f : A → Lift E} {o : E} {N : ℕ}
variable [FiniteDimensional ℝ E] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace E] [BorelSpace E] {q : Core Ω f}
    (ho : o ∈ Ω)
variable [Nonempty A] [Nontrivial E] {T : Finset (UnitVector E)}
  (fine : resolves T) {J : Type*} (v : J → Path A)

open Angles Cells Step Dictionary.MetricCode

omit [MeasurableSpace E] [BorelSpace E] [Fintype A] [MeasurableSpace A]
  [MeasurableSingletonClass A] [Nonempty A] [Nontrivial E] [FiniteDimensional ℝ E] in
theorem reportFactor_nn (q : Core Ω f) :
    0 ≤ q.radiusFactor * max 1 q.c.constant + 2 := by
  have := q.radiusFactor_nn
  positivity

def reportFactor (q : Core Ω f) :=
  (2*(q.radiusFactor*max 1 q.c.constant)+2)*(2*q.c.distortion)

include fine in
theorem positions_locate [Nonempty J] (N n s : ℕ) :
    locates f o q.reportFactor n (q.positions ho N T v n s) := by
  let j : J := Classical.arbitrary _
  intro x y same
  have h := q.positions_nested ho v N T n (Nat.zero_le s) x same
  obtain ⟨tag,low⟩ := q.samples_close ho fine v N n 0 x y h
  have e := low j
  rw [Nat.add_zero,←q.insert_point ho,←q.insert_point ho] at e
  have a := q.close_position ho n x (v j)
  have b := q.close_position ho n y (v j)
  rw [tag,dist_comm] at b
  apply (dist_triangle _ _ _).trans
  apply (add_le_add a ((dist_triangle _ _ _).trans (add_le_add e b))).trans
  have t := (q.level_lower ho n x).trans
    (mul_le_mul_of_nonneg_left (q.magnitude_bounds ho n x).2 (by norm_num))
  have nn : 0 ≤ 2*(q.radiusFactor*max 1 q.c.constant)+2 := by
    have := q.radiusFactor_nn
    positivity
  exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left t nn).trans_eq
    (show _ = q.reportFactor * localScale f o n x by unfold reportFactor; ring))

variable [Fintype J] (p : Process A)

omit [Nontrivial E] in
theorem added_digits (N : ℕ) (T : Finset (UnitVector E)) (n s : ℕ) :
    Cells.entropy p.law univ (q.positions ho N T v n s) (q.positions ho N T v n 0) ≤
      Dictionary.Natural.fee (Option (J × (Short A N × ↥T))) (2^s) := by
  let g := q.readings ho N T
  have e := Windows.box_price p.law MeasurableSet.univ
    (name g v (level f o n) n s) (2^s)
    (name_eq g v _ n (level_depends _ _ _) s)
    (Y := report g v (level f o n) n 0) (fun x _ y _ h => by
      simpa only [zero_add] using name_count g v _ n (level_depends f o n) 0 s x y h)
  rw [probReal_univ,one_mul] at e
  exact e

end Core
end CutOverlaps.Lorentz
end

/-! Conditional costs pass from the observations back to the unchanged spelling marginal. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped Classical
namespace CutOverlaps
open Cells Dictionary.MetricCode Dictionary.MetricCode.Independent

variable {A E : Type*} [MeasurableSpace A] [MeasurableSpace E] (p : Process A)

theorem Observation.price (Y : Observation (Path A) E) {R X : Cells (Path A)}
    (le : X.refines R) :
    Y.alone p X ≤ Y.alone p R + entropy p.law univ X R := by
  rw [Y.decompose p le]
  exact add_le_add le_rfl ((Y.cost_le p.law X R (blank E)).trans
    (entropy_mono p.law MeasurableSet.univ X (fst _ _)))

theorem Observation.weaker (Y : Observation (Path A) E) {R X : Cells (Path A)}
    (le : X.refines R) : Y.alone p R ≤ Y.alone p X := by
  rw [Y.decompose p le]
  exact le_add_of_nonneg_right (Y.cost_nonneg _ _ _)

variable [Fintype A] [MeasurableSingletonClass A]
theorem Step.first_cover (n : ℕ) (ν : Measure (Path A)) [IsProbabilityMeasure ν] :
    covers (words A n) p.law (glue n p.law ν) := by
  intro S mS known
  have eq : joinAt n ⁻¹' S = S ×ˢ (univ : Set (Path A)) := by
    ext z
    change joinAt n z ∈ S ↔ z.1 ∈ S ∧ z.2 ∈ (univ : Set (Path A))
    exact ⟨fun h => ⟨known _ h (show z.1 ∈ (words A n).atPoint (joinAt n z)
      from (front_block n z.1 z.2).symm),trivial⟩,
      fun h => known _ h.1 (show joinAt n z ∈ (words A n).atPoint z.1
        from front_block n z.1 z.2)⟩
  rw [glue,Measure.real,Measure.real,Measure.map_apply (measurable_joinAt _) mS,eq,Measure.prod_prod,
    measure_univ,mul_one]

end CutOverlaps

namespace CutOverlaps.Lorentz
open Components Phase
namespace Core
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω K : Set E} {f : A → Lift E} {o : E} {N : ℕ}
variable [FiniteDimensional ℝ E] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace E] [BorelSpace E] {q : Core Ω f}
    (ho : o ∈ Ω)
variable [Nonempty A] [Nontrivial E] {T : Finset (UnitVector E)}
  (fine : resolves T) {J : Type*} (v : J → Path A)

variable [Fintype J]

theorem fixed_hidden (late : q.Late N) (p : Process A) (fine : resolves T) (s : ℕ) :
    Tendsto (fun n : ℕ => (q.source ho).alone p (q.positions ho N T v n s) / n)
      atTop (𝓝 0) := by
  let c := Dictionary.Natural.fee (Option (J × (Short A N × ↥T))) (2^s)
  have high := (q.initial_hidden ho v late p fine).add
    ((tendsto_const_nhds (x := c)).div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds high
    (fun n => div_nonneg ((q.source ho).alone_nonneg p _) (Nat.cast_nonneg _)) ?_
  intro n
  dsimp
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact ((q.source ho).price p (q.positions_nested ho v N T n (Nat.zero_le s))).trans
    (add_le_add le_rfl (q.added_digits ho v p N T n s))

end Core
end CutOverlaps.Lorentz
end

/-! Fixed-length experiments at all dyadic scales give a report to any exponential precision. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz
open Components Phase
namespace Core
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω K : Set E} {f : A → Lift E} {o : E} {N : ℕ}
variable [FiniteDimensional ℝ E] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace E] [BorelSpace E] {q : Core Ω f}
    (ho : o ∈ Ω)
variable [Nonempty A] [Nontrivial E] {T : Finset (UnitVector E)}
  (fine : resolves T) {J : Type*} (v : J → Path A)
variable [Fintype J] [Nonempty J] (p : Process A)
open Step Dictionary.MetricCode Cells

def fixedTests (q : Core Ω f) (ho : o ∈ Ω) (p : Process A) (N : ℕ)
    (T : Finset (UnitVector E)) (v : J → Path A) : Prop :=
  ∀ b : ℕ, 0 < b → ∃ k m s d : ℕ, ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
    ∀ᶠ n : ℕ in atTop, ∃ μ O,
      Woven p k μ ∧ covers (words A n) p.law μ ∧ visible (q.source ho) n m O ∧
      distinguishes (q.readings ho N T) v (level f o n) n μ O s b d γ

theorem samples_hidden (late : q.Late N) (fine : resolves T)
    (tests : q.fixedTests ho p N T v) (L : ℕ) :
    Tendsto (fun n : ℕ => (q.source ho).alone p (q.positions ho N T v n (L*n)) / n)
      atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le
    (div_nonneg ((q.source ho).alone_nonneg p _) (Nat.cast_nonneg _)),?_⟩
  intro ε hε
  let I := Short A N × ↥T
  let A₀ := sampleOverhead J I
  have pa : 0 < A₀ := add_pos_of_pos_of_nonneg one_pos (fee_nn _ _)
  obtain ⟨b,lb⟩ := exists_nat_gt ((L:ℝ)*A₀/(ε/4))
  have pb : (0:ℝ) < b := lt_of_le_of_lt (by positivity) lb
  obtain ⟨k,m,s,d,γ,pg,unit,all⟩ := tests b (Nat.cast_pos.mp pb)
  let D := sampleFactor J I b d γ
  have nn : 0 ≤ D :=
    mul_nonneg (div_nonneg (fee_nn _ _) (reward_pos one_pos pg).le) (Nat.cast_nonneg _)
  let δ := (ε/4)/(D+1)
  have pd : 0 < δ := by unfold δ; positivity
  have ec : D*δ < ε/4 := by
    have e : (D+1)*δ = ε/4 := mul_div_cancel₀ _ (by positivity)
    linarith only [pd,e]
  let w := (L:ℝ)/b
  have small : w*A₀ < ε/4 := by
    unfold w
    rw [div_mul_eq_mul_div,div_lt_iff₀ pb,mul_comm _ (b:ℝ)]
    exact (div_lt_iff₀ (by positivity : 0 < ε/4)).mp lb
  have early := (q.fixed_hidden ho v late p fine s).eventually_lt_const
    (by positivity : (0:ℝ) < ε/4)
  have cost := q.local_price ho p k m q.reportFactor pd
  filter_upwards [all,early,cost,Signal.line small A₀,eventually_gt_atTop 0]
    with n data price bound slack big
  obtain ⟨μ,O,hμ,cov,obs,test⟩ := data
  letI := hμ.prob
  let h := Signal.linearLevel w n
  let R := q.positions ho N T v n
  have le : L*n ≤ s+h*b := by
    apply Nat.le_add_left_of_le
    apply Nat.cast_le (α := ℝ) |>.mp
    simp only [Nat.cast_mul]
    calc
      _ = w*n*b := by unfold w; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Signal.lower w n) pb.le
  have fee := bound μ hμ _ _ (q.positions_seen ho v N T n s)
    (q.positions_locate ho fine v N n s) obs
  have step : Cells.entropy p.law univ (R (s+h*b)) (R s) ≤ h*A₀ + D*(δ*n) :=
    (cov.price (q.positions_seen ho v N T n _) (q.positions_seen ho v N T n _)).trans
      ((bands _ _ _ _ μ O (level_depends _ _ _) pg unit test h).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left fee nn)))
  have low : (h:ℝ)*A₀ ≤ ε/4*n := by
    have e := mul_le_mul_of_nonneg_right (Signal.upper (by unfold w; positivity : 0 ≤ w) n) pa.le
    unfold h
    linarith only [slack,e]
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr big
  have r := (q.source ho).weaker p (q.positions_nested ho v N T n le)
  have u := (q.source ho).price p
    (q.positions_nested ho v N T n (Nat.le_add_right s (h*b)))
  apply (div_lt_iff₀ hn).mpr
  refine (r.trans u).trans_lt ?_
  exact (add_le_add ((div_lt_iff₀ hn).mp price).le step).trans_lt (by
    linarith only [low,mul_lt_mul_of_pos_right ec hn,mul_pos hε hn])

end Core
end CutOverlaps.Lorentz
end

/-! An exponential report for the actual maps. A finite norming family replaces a Taylor polynomial. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz
open Components Phase
namespace Core
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω K : Set E} {f : A → Lift E} {o : E} {N : ℕ}
variable [FiniteDimensional ℝ E] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace E] [BorelSpace E] {q : Core Ω f}
    (ho : o ∈ Ω)
variable [Nonempty A] [Nontrivial E] {T : Finset (UnitVector E)}
  (fine : resolves T) {J : Type*} (v : J → Path A)

def normsProducts (f : A → Lift E) (o : E) (v : J → Path A) (C : ℝ) : Prop :=
  ∀ n (x y : Path A), ∀ r : ℝ, 0 ≤ r →
    (∀ j, dist (evaluate (multiply f n x).act (point f o (v j)))
      (evaluate (multiply f n y).act (point f o (v j))) ≤ r) →
    ∀ z ∈ range (point f o), dist (evaluate (multiply f n x).act z)
      (evaluate (multiply f n y).act z) ≤ C*r

theorem precision {r C : ℝ} (pr : 0 < r) (pc : 0 < C) :
    ∃ L : ℕ, ∀ᶠ n : ℕ in atTop, C * (2 * period (L*n)) ≤ r^n := by
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨L,low⟩ := (lim.eventually_lt_const (half_pos pr)).exists
  refine ⟨L,?_⟩
  filter_upwards [lim.eventually_lt_const (show (0:ℝ) < 1/(2*C) by positivity)] with n small
  rw [period,tolerance_nat,pow_mul]
  have h := pow_le_pow_left₀ (by positivity) low.le n
  rw [div_eq_mul_one_div r, mul_pow] at h
  have u := (lt_div_iff₀ (by positivity : (0:ℝ) < 2*C)).mp small
  calc
    _ ≤ C * (2 * (r^n * (1/2)^n)) := by gcongr
    _ = r^n * ((1/2)^n * (2*C)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) u.le

variable [Fintype J] [Nonempty J] (p : Process A)

theorem exponential (late : q.Late N) (fine : resolves T)
    (tests : q.fixedTests ho p N T v) {C : ℝ} (pc : 0 < C) (norm : normsProducts f o v C)
    {r : ℝ} (pr : 0 < r) :
    ∃ R : ℕ → Cells (Path A), (∀ n, (words A n).refines (R n)) ∧
      (∀ᶠ n : ℕ in atTop, accurate f o n (R n) (r^n)) ∧
      Tendsto (fun n : ℕ => (q.source ho).alone p (R n) / n) atTop (𝓝 0) := by
  obtain ⟨L,fit⟩ := precision pr pc
  refine ⟨fun n => q.positions ho N T v n (L*n),fun n => q.positions_seen ho v N T n _,
    ?_,q.samples_hidden ho v p late fine tests L⟩
  filter_upwards [fit] with n high
  intro x y h z hz
  have small := (q.samples_close ho fine v N n _ x y h).2
  have lo := period_pos (L*n)
  apply le_trans _ high
  exact norm n x y _ (by positivity) (fun j => (small j).trans
    (mul_le_mul_of_nonneg_left (TestGeometry.mesh_mono (Nat.le_add_left _ _)) (by norm_num))) z hz

end Core
end CutOverlaps.Lorentz
end

/-! A decision tree on the retained roots only. Unlikely roots are paid for directly. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Step
open Cells Dictionary.MetricCode Decision Components

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W R V O : Cells Ω} {β δ : ℝ} {S : Set Ω}

theorem cap {a : ℝ} (size : W.parts.card * tolerance a ≤ 1)
    (reads : W.refines V) (mS : MeasurableSet S) :
    entropy μ S V (blank Ω) ≤ μ.real S * a := by
  have z : entropy μ S V W = 0 := by
    simp only [entropy,score,absorbed reads,sub_self,integral_zero]
  have rel := balance μ S V (blank Ω) W
  rw [pair_unit,pair_unit,z] at rel
  linarith only [rel,entropy_nonneg μ mS W V,Angles.cell_ceiling μ mS W (blank Ω) size]

theorem grove (r : W.refines R) (v : W.refines V) (mS : MeasurableSet S)
    (known : W.refines (flag S mS))
    {a : ℝ} (size : W.parts.card * tolerance a ≤ 1) (nn : 0 ≤ a)
    (hd : 0 < δ) (hb : 0 < β) (scale : 48 ≤ β * bits δ)
    (build : ∀ D ∈ (R.pair (flag S mS)).parts, D ⊆ S → Tree μ W V O β δ D) :
    entropy μ univ V R ≤ 1 + μ.real Sᶜ * a + 24/β * cmi μ W O R := by
  let Q := R.pair (flag S mS)
  have main : entropy μ univ V Q ≤ μ.real Sᶜ * a + 24/β * cmi μ W O Q := by
    rw [cmi_symm,cmi,entropy_base μ V Q,entropy_base μ O Q,entropy_rows,
      ←Finset.sum_sub_distrib,Finset.mul_sum,←Q.mass_sum μ mS.compl,Finset.sum_mul,
      ←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro D hD
    have md := Q.part_meas hD
    by_cases sub : D ⊆ S
    · exact ((build D hD sub).bound md hd hb scale).trans
        (le_add_of_nonneg_left (mul_nonneg measureReal_nonneg nn))
    have out : D ⊆ Sᶜ := by
      intro x hx hx'
      apply sub
      rw [←Q.eq_of_mem hD hx]
      simpa only [flag,hx',if_true] using (R.snd (flag S mS) x)
    rw [inter_eq_right.mpr out]
    refine (cap μ size v md).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (sub_nonneg.mpr (entropy_mono μ md O ?_))))
    exact fun _ => by rw [blank_at]; exact subset_univ _
  have info : cmi μ W O Q ≤ cmi μ W O R := by
    rw [cmi_symm,cmi_symm μ W O R,cmi,cmi,
      Cells.pair_comm Q,absorbed (r.pair known),Cells.pair_comm R W,absorbed r]
    exact sub_le_sub (entropy_mono μ MeasurableSet.univ O (fst _ _)) le_rfl
  have inc := gain μ MeasurableSet.univ V R (flag S mS) W r v
  have fee := binary_bound μ _ R (flag_size mS)
  rw [probReal_univ] at fee
  unfold Q at main
  linarith only [inc,fee,main,entropy_nonneg μ MeasurableSet.univ (flag S mS) W,
    mul_le_mul_of_nonneg_left info (show 0 ≤ 24/β by positivity)]

end CutOverlaps.Step
end

/-! One test per spelling and occupied scale suffices, without a minimum spacing assumption. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Step
open Cells Dictionary.MetricCode Decision Components

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W R V O : Cells Ω} {β δ : ℝ} {S : Set Ω}

variable {I X : Type*} [Fintype I] [Nonempty I] [PseudoMetricSpace X]
    {code : Ω → I} {x : I → X} {j : ℕ}

def occupied (code : Ω → I) (x : I → X) (k : ℕ) :=
  ∃ z y : Ω, tolerance ((k+1:ℕ) : ℝ) < dist (x (code z)) (x (code y)) ∧
    dist (x (code z)) (x (code y)) ≤ tolerance k

omit [IsProbabilityMeasure μ] [Fintype I] [Nonempty I] in
theorem choose_band (D : Set Ω) (start : spans x (code '' D) j)
    (solves : ∀ z y, dist (x (code z)) (x (code y)) = 0 → y ∈ V.atPoint z)
    (live : ¬ Solved μ V D) :
    ∃ k ≥ j, occupied code x k ∧ spans x (code '' D) k ∧ ¬ spans x (code '' D) (k+1) := by
  have apart : ∃ z ∈ D, ∃ y ∈ D, 0 < dist (x (code z)) (x (code y)) := by
    by_contra! e
    exact live (ae_of_all _ fun z hz => ae_of_all _ fun y hy =>
      solves z y (le_antisymm (e z hz y hy) dist_nonneg))
  obtain ⟨z,hz,y,hy,d⟩ := apart
  have lim : Tendsto (fun i : ℕ => tolerance (i : ℝ)) atTop (𝓝 0) := by
    simp only [tolerance_nat]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨i,le,lo⟩ := ((eventually_ge_atTop j).and (lim.eventually_lt_const d)).exists
  have miss : ¬spans x (code '' D) i :=
    fun h => lo.not_ge (h _ (mem_image_of_mem _ hz) _ (mem_image_of_mem _ hy))
  obtain ⟨k,low,_,cover,stop⟩ := last_span le start miss
  refine ⟨k,low,?_,cover,stop⟩
  unfold spans at stop
  push Not at stop
  obtain ⟨_,⟨w,hw,rfl⟩,_,⟨u,hu,rfl⟩,high⟩ := stop
  exact ⟨w,u,high,cover _ (mem_image_of_mem _ hw) _ (mem_image_of_mem _ hu)⟩

theorem probe_tree (D : Set Ω) (mD : MeasurableSet D) (st : Stable W D)
    (known : Indexing W code) (hd : 0 < δ)
    (floor : ∀ z ∈ D, δ ≤ μ.real (W.atPoint z))
    (start : spans x (code '' D) j)
    (solves : ∀ z y, dist (x (code z)) (x (code y)) = 0 → y ∈ V.atPoint z)
    (test : ∀ k ≥ j, occupied code x k → AtBand μ W O univ code x k (β/2) δ) :
    Tree μ W V O β δ D := by
  refine Cuts.build ?_ mD st
  intro U sub mU sat live
  have first : spans x (code '' U) j := fun _ hi _ hj =>
    start _ (image_mono sub hi) _ (image_mono sub hj)
  obtain ⟨k,le,used,cover,stop⟩ := choose_band μ U first solves live
  obtain ⟨B,small,⟨z,hz,hb⟩,sep⟩ := orient μ mU known stop
  obtain ⟨E,mE,read,good,bad⟩ := ((test k le used).mono (subset_univ U)).combine hd.le cover sep
  let A := code ⁻¹' B
  have mA := known.side B
  have see := known.read B
  have left := sat.left see
  have right := sat.right see
  have cost : δ ≤ μ.real (U ∩ A) := (floor z (sub hz)).trans
    (measureReal_mono (left z ⟨hz,hb⟩))
  refine ⟨A,mA,see,⟨⟨E,mE,read,small,hd.trans_le cost,
    (mul_le_of_le_one_right hd.le ((measureReal_mono (subset_univ U)).trans_eq probReal_univ)).trans cost,?_,?_⟩⟩⟩
  · have h := left.aggregate (mU.inter mA) MeasurableSet.univ mE
      (ae_of_all μ fun a => mem_univ a) (u := β/2) (v := 1) (fun a ha _ => by
        rw [univ_inter,one_mul]; exact good a ha.1 ha.2)
    rw [univ_inter,one_mul,←inter_assoc,inter_comm E U] at h
    exact h
  · have h := right.aggregate (mU.inter mA.compl) mE MeasurableSet.univ
      (ae_of_all μ fun a => mem_univ a) (u := 1) (v := δ) (fun a ha _ => by
        rw [univ_inter,one_mul]; exact bad a ha.1 ha.2)
    rw [univ_inter,one_mul,←inter_assoc,inter_comm E U] at h
    exact h

end CutOverlaps.Step
end

/-! All the way to the exact target. The information cost of the discarded spellings is bounded uniformly in length. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Step
open Cells Dictionary.MetricCode Decision Components

open Levels Phase
variable {A X : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype A] [Nonempty A] [PseudoMetricSpace X] {n j : ℕ}
  (μ : Measure (Path A)) [IsProbabilityMeasure μ] {R V O : Cells (Path A)}
  {β : ℝ} {x : Word A n → X}

def reserve (A : Type*) [Fintype A] (n : ℕ) := (Fintype.card A+1)*n

theorem card_bound (A : Type*) [Fintype A] (n : ℕ) :
    (Fintype.card (Word A n) : ℝ) ≤ 2^(Fintype.card A*n) := by
  simp only [Word,Fintype.card_fun,Fintype.card_fin,pow_mul]
  exact_mod_cast Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := Fintype.card A)).le n

theorem exact_cost (r : (words A n).refines R) (v : (words A n).refines V)
    (hb : 0 < β) (large : 48 ≤ β * n)
    (start : ∀ z y, y ∈ R.atPoint z →
      dist (x (block 0 n z)) (x (block 0 n y)) ≤ period j)
    (solves : ∀ z y, dist (x (block 0 n z)) (x (block 0 n y)) = 0 → y ∈ V.atPoint z)
    (tests : ∀ k ≥ j, occupied (block 0 n) x k →
      AtBand μ (words A n) O univ (block 0 n) x k (β/2) (period (reserve A n))) :
    entropy μ univ V R ≤ 1 + Fintype.card A + 24/β * cmi μ (words A n) O R := by
  let m := reserve A n
  let W := words A n
  let S := retained μ W m
  let F := flag S (retained_meas μ W m)
  have card : (W.parts.card:ℝ) * tolerance ((Fintype.card A*n : ℕ):ℝ) ≤ 1 := by
    rw [tolerance_nat,div_pow,one_pow,←div_eq_mul_one_div,div_le_one (by positivity)]
    exact (Nat.cast_le.mpr (word_count n)).trans
      (by simpa only [Word,Fintype.card_fun,Fintype.card_fin] using card_bound A n)
  have scale : 48 ≤ β * bits (period m) := by
    rw [period,Angles.bits_tolerance]
    exact large.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_left n (Nat.succ_pos _))) hb.le)
  have price : μ.real Sᶜ * ((Fintype.card A*n:ℕ):ℝ) ≤ Fintype.card A := by
    have low := word_leakage μ n
    have aux : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have upper : (n:ℝ) * μ.real Sᶜ ≤ 1 :=
      (mul_le_mul_of_nonneg_right aux measureReal_nonneg).trans low
    rw [Nat.cast_mul,mul_comm, mul_assoc]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) upper
  refine le_trans (grove μ r v (retained_meas μ W m) (retained_read μ W m) card
    (Nat.cast_nonneg _) (period_pos m) hb scale ?_) (add_le_add (add_le_add le_rfl price) le_rfl)
  intro D hD sub
  have stable : Stable W D := by
    intro z hz
    rw [←(R.pair F).eq_of_mem hD hz]
    exact (r.pair (retained_read μ W m)) z
  refine probe_tree μ D ((R.pair F).part_meas hD) stable
    (fun _ _ h => h) (period_pos m) ?_ ?_ solves tests
  · intro z hz
    rw [period,tolerance_nat,div_pow,one_pow,div_le_iff₀ (by positivity),mul_comm]
    exact sub hz
  rintro _ ⟨z,hz,rfl⟩ _ ⟨y,hy,rfl⟩
  apply start
  apply R.fst F z
  rwa [(R.pair F).eq_of_mem hD hz]

end CutOverlaps.Step
end

/-! A zero distance of the samples detects the exact product in the full span. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz
open Components Phase
namespace Core
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω K : Set E} {f : A → Lift E} {o : E} {N : ℕ}
variable {J : Type*} (v : J → Path A)
def measuresAt (f : A → Lift E) (o : E) (v : J → Path A) {n : ℕ} (w : Word A n) (i : J) :=
  evaluate (product f (List.ofFn w)).act (point f o (v i))

@[simp]
theorem measures_block (n : ℕ) (x : Path A) (i : J) :
    measuresAt f o v (block 0 n x) i = evaluate (multiply f n x).act (point f o (v i)) := by
  rw [measuresAt,product_path]

variable [FiniteDimensional ℝ E] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype J] {q : Core Ω f} (ho : o ∈ Ω)
open Step Cells

omit [FiniteDimensional ℝ E] [Fintype A] [MeasurableSingletonClass A] in
theorem sample_near {r : ℝ} (nn : 0 ≤ r) {n : ℕ} {R : Cells (Path A)}
    (acc : accurate f o n R r) (z y : Path A) (same : y ∈ R.atPoint z) :
    dist (measuresAt f o v (block 0 n z)) (measuresAt f o v (block 0 n y)) ≤ r := by
  apply (dist_pi_le_iff nn).mpr
  intro i
  rw [measures_block,measures_block]
  exact acc z y same _ (mem_range_self _)

variable [Nonempty A]
include q ho in
theorem sample_solves {C : ℝ} (norm : normsProducts f o v C)
    (span : hull (range (point f o)) = ⊤)
    (moves : ¬∃ x : Option E, ∀ i, (f i).act x = x) (n : ℕ) (z y : Path A)
    (eq : dist (measuresAt f o v (block 0 n z)) (measuresAt f o v (block 0 n y)) = 0) :
    y ∈ (productLabel (ambient f) n).atPoint z := by
  have a := norm n z y 0 le_rfl (fun i => by
    rw [←measures_block,←measures_block,dist_eq_zero.mp eq,dist_self])
  rw [mul_zero] at a
  have same : ∀ u ∈ range (point f o),
      (multiply f n y).act (some u) = (multiply f n z).act (some u) := by
    intro u hu
    have forward (x : Path A) : (multiply f n x).forward (range (point f o)) := by
      rw [← product_path]
      exact product_forward f (q.range_forward ho) _
    rw [(multiply f n y).eval_eq (forward y) hu,(multiply f n z).eval_eq (forward z) hu,
      dist_le_zero.mp (a _ hu)]
  have h := (multiply f n y).on_hull _ same (q.rich ho rfl moves)
  apply (product_eq _ _ _ _).mpr
  funext t
  rw [ambient_read,ambient_read]
  exact ((multiply f n y).hull_data _ h (show t ∈ sphere (hull (range (point f o))) by
    rw [span]; trivial)).1

end Core
end CutOverlaps.Lorentz
end

/-! From visible tests to the dimension formula. No upper cutoff on the resolution of the final tests is required. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz
open Components Phase
namespace Core
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω K : Set E} {f : A → Lift E} {o : E} {N : ℕ}
variable [FiniteDimensional ℝ E] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace E] [BorelSpace E] {q : Core Ω f}
    (ho : o ∈ Ω)
variable [Nonempty A] [Nontrivial E] {T : Finset (UnitVector E)}
  (fine : resolves T) {J : Type*} (v : J → Path A)
variable [Fintype J] [Nonempty J] (p : Process A)
open Step Cells Dictionary.MetricCode Decision

def exactTests (q : Core Ω f) (ho : o ∈ Ω) (p : Process A) (v : J → Path A) : Prop :=
  ∃ h B D : ℕ, ∃ β : ℝ, 0 < β ∧
    ∀ᶠ n : ℕ in atTop, ∃ m ≤ B*n, ∃ μ O, Woven p h μ ∧ covers (words A n) p.law μ ∧
      visible (q.source ho) n m O ∧
      ∀ k ≥ D*n, occupied (block 0 n) (measuresAt f o v) k →
        AtBand μ (words A n) O univ (block 0 n) (measuresAt f o v) k (β/2) (period (reserve A n))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype A] [MeasurableSingletonClass A]
  [BorelSpace E] [Nonempty A] [Nontrivial E] in
theorem price_after (Y : Observation (Path A) E) (R P : Cells (Path A)) :
    Y.alone p P ≤ Y.alone p R + Cells.entropy p.law univ P R := by
  have h := (Y.weaker p (snd R P)).trans (Y.price p (fst R P))
  have eq : (R.pair (R.pair P)) = R.pair P := by
    rw [← Cells.pair_assoc,absorbed (show R.refines R from fun _ => Subset.rfl)]
  simpa only [Cells.entropy,score,eq] using h

theorem exclude (late : q.Late N) (fine : resolves T)
    (span : hull (range (point f o)) = ⊤)
    (moves : ¬∃ x : Option E, ∀ i, (f i).act x = x) {C : ℝ} (pc : 0 < C)
    (norm : normsProducts f o v C)
    (fixed : q.fixedTests ho p N T v) (full : q.exactTests ho p v)
    {δ : ℝ} (pd : 0 < δ)
    (loss : ∀ᶠ n : ℕ in atTop, n * δ ≤ (q.source ho).alone p (productLabel (ambient f) n)) :
    False := by
  obtain ⟨h,B,D,β,pb,tests⟩ := full
  obtain ⟨r,pr,_,cost⟩ := q.continuation_price ho p B h
  obtain ⟨R,read,close,small⟩ :=
    q.exponential ho v p late fine fixed pc norm (lt_min pr (period_pos D))
  let ε := (δ/4) / (24/β)
  have positive : 0 < ε := by unfold ε; positivity
  have lin := Signal.line (by linarith : δ/4 < δ/2) (1+Fintype.card A)
  have big : ∀ᶠ n : ℕ in atTop, 48 ≤ β*n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (48/β))] with n le
    exact (div_le_iff₀' pb).mp le
  obtain ⟨n,live,high,inc,low,acc,bound,data,slack⟩ :=
    ((eventually_gt_atTop 0).and (big.and (loss.and ((small.eventually_lt_const
      (show 0 < δ/4 by positivity)).and (close.and ((cost ε positive).and
      (tests.and lin))))))).exists
  obtain ⟨m,le,μ,O,w,cov,vis,ex⟩ := data
  letI := w.prob
  have ok (u : ℝ) (le : min r (period D) ≤ u) : accurate f o n (R n) (u^n) :=
    fun z y e x hx => (acc z y e x hx).trans
      (pow_le_pow_left₀ (lt_min pr (period_pos D)).le le n)
  have price := bound m le μ w _ _ (read n) (ok _ (min_le_left _ _)) vis
  have start := sample_near v (pow_nonneg (period_pos D).le n) (ok _ (min_le_right _ _))
  rw [show period D ^ n = period (D*n) by simp only [period,tolerance_nat,pow_mul]] at start
  have word : (words A n).refines (productLabel (ambient f) n) :=
    fun _ _ e => (product_eq _ _ _ _).mpr (multiply_depends _ n e)
  have charge := (cov.price word (read n)).trans
    (exact_cost μ (read n) word pb high start (q.sample_solves v ho norm span moves n) ex)
  have cut := charge.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left price (show 0 ≤ 24/β by positivity)))
  have rate : 24/β * (ε*n) = δ/4*n := by
    rw [←mul_assoc,show 24/β * ε = δ/4 from mul_div_cancel₀ _ (by positivity)]
  rw [rate] at cut
  have pn : (0:ℝ) < n := Nat.cast_pos.mpr live
  linarith only [slack,cut,(div_lt_iff₀ pn).mp low,
    inc.trans (price_after p (q.source ho) (R n) _),mul_pos pd pn]

end Core
end CutOverlaps.Lorentz
end
