import CutOverlaps.EntropyProfile
import CutOverlaps.NaturalMean
import CutOverlaps.PairBudgetTree
import CutOverlaps.PairMetricGrid
import CutOverlaps.PastBadMeasure
import CutOverlaps.ProfileCost
import CutOverlaps.RotationBudget
import CutOverlaps.RotationIndependent
import CutOverlaps.RotationWindows
import CutOverlaps.SignalAC
import CutOverlaps.SignalReading

/-! A bounded-depth tree of independent concatenations, with arbitrary lengths at every internal node. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Step
open Dictionary.MetricCode.Independent
variable {A : Type*} [MeasurableSpace A] {p : Process A}
    {k l : ℕ} {μ ν : Measure (Path A)}

inductive Woven (p : Process A) : ℕ → Measure (Path A) → Prop
  | source (k : ℕ) : Woven p k p.law
  | join {k : ℕ} {μ ν : Measure (Path A)} (m : ℕ)
      (left : Woven p k μ) (right : Woven p k ν) : Woven p (k+1) (glue m μ ν)

theorem Woven.prob (h : Woven p k μ) : IsProbabilityMeasure μ := by
  induction h with
  | source => infer_instance
  | join m a b u v => exact glue_prob _

theorem Woven.mono (h : Woven p k μ) (le : k ≤ l) : Woven p l μ := by
  induction h generalizing l with
  | source => exact .source _
  | join m a b u v =>
    cases l with
    | zero => omega
    | succ l => exact .join m (u (by omega)) (v (by omega))

theorem Woven.append (x : Woven p k μ) (m : ℕ) (y : Woven p l ν) :
    Woven p (max k l + 1) (glue m μ ν) :=
  .join m (x.mono (le_max_left _ _)) (y.mono (le_max_right _ _))

end CutOverlaps.Step
end

/-! Discarding the edges of large relative entropy controls every bounded observable at once. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CutOverlaps.Step
open Cells Dictionary.MetricCode

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {P Q O : Cells Ω} {γ : ℝ}

def quiet (O P Q : Cells Ω) (γ : ℝ) : Set Ω :=
  {x | divergence μ O (Q.atPoint x) (P.atPoint x) < reward 1 γ * μ.real (Q.atPoint x)}

omit [IsFiniteMeasure μ] in
theorem quiet_measurable (le : Q.refines P) : MeasurableSet (quiet μ O P Q γ) := by
  apply Angles.cells_measurable Q
  intro x hx y hy
  simp only [quiet,mem_setOf_eq,Q.stable hy,P.stable (le _ hy)]
  exact hx

theorem quiet_live (le : Q.refines P) {x : Ω} (hx : x ∈ quiet μ O P Q γ) (p : 0 < γ) :
    0 < μ.real (Q.atPoint x) := by
  have nn := divergence_nonneg μ (P.meas x) (Q.meas x) (le x) O
  exact pos_of_mul_pos_right (nn.trans_lt hx) (reward_pos one_pos p).le

theorem quiet_price (le : Q.refines P) (p : 0 < γ) :
    reward 1 γ * μ.real (quiet μ O P Q γ)ᶜ ≤ cmi μ Q O P := by
  let B := (quiet μ O P Q γ)ᶜ
  have mb : MeasurableSet B := (quiet_measurable μ le).compl
  rw [parent_information,← P.mass_sum μ mb,Finset.mul_sum]
  refine Finset.sum_le_sum fun D hd => ?_
  have md := P.part_meas hd
  rw [profit_sum μ md,← Q.mass_sum μ (mb.inter md),Finset.mul_sum]
  refine Finset.sum_le_sum fun U hu => ?_
  have nu := divergence_nonneg μ md (md.inter (Q.part_meas hu)) inter_subset_left O
  rcases (B ∩ D ∩ U).eq_empty_or_nonempty with empty|⟨x,hx⟩
  · rw [empty,measureReal_empty,mul_zero]
    exact nu
  have d := P.eq_of_mem hd hx.1.2
  have u := Q.eq_of_mem hu hx.2
  have sub : U ⊆ D := by rw [←u,←d]; exact le x
  have small : reward 1 γ * μ.real U ≤ divergence μ O U D := by
    rw [←u,←d]
    exact not_lt.mp hx.1.1
  rw [inter_eq_right.mpr sub]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right)
    (reward_pos one_pos p).le).trans small

theorem quiet_mean (le : Q.refines P) (p : 0 < γ) (unit : γ ≤ 1)
    {x : Ω} (hx : x ∈ quiet μ O P Q γ) {g : Ω → ℝ}
    (known : O.Known g) (bounded : ∀ y, g y ∈ Icc 0 1) :
    |mean μ (Q.atPoint x) g - mean μ (P.atPoint x) g| < γ/2 := by
  let v := mean μ (Q.atPoint x) g - mean μ (P.atPoint x) g
  have bound (t : ℝ) (h : |t| ≤ 1/2) : t*v-2*t^2 < γ^2/32 := by
    have live := quiet_live μ le hx p
    have u := tilt μ (P.meas x) (Q.meas x) (le x) live known bounded h
    have z := u.trans_lt (mul_lt_mul_of_pos_right hx log_two_pos)
    rw [reward,one_mul,mul_right_comm,div_mul_cancel₀ _ log_two_pos.ne',mul_comm (γ^2/32)] at z
    exact lt_of_mul_lt_mul_left z live.le
  change |v| < _
  have a := bound (γ/8) (by rw [abs_le]; constructor <;> linarith)
  have b := bound (-(γ/8)) (by rw [abs_le]; constructor <;> linarith)
  rw [abs_lt]
  constructor <;> apply lt_of_mul_lt_mul_left _ p.le <;> nlinarith only [a,b]

theorem quiet_pair (le : Q.refines P) (p : 0 < γ) (unit : γ ≤ 1)
    {x y : Ω} (hx : x ∈ quiet μ O P Q γ) (hy : y ∈ quiet μ O P Q γ) (same : y ∈ P.atPoint x)
    {g : Ω → ℝ} (known : O.Known g) (bounded : ∀ z, g z ∈ Icc 0 1) :
    |mean μ (Q.atPoint x) g - mean μ (Q.atPoint y) g| < γ := by
  have u := quiet_mean μ le p unit hx known bounded
  have v := quiet_mean μ le p unit hy known bounded
  rw [P.stable same] at v
  exact (abs_sub_le _ _ _).trans_lt (by
    rw [abs_sub_comm (mean μ (P.atPoint x) g)]
    linarith only [u,v])

end CutOverlaps.Step
end

/-! Charge a report and the next spelling jointly. No inversion of the approximate prefix is required. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped Classical
namespace CutOverlaps.Observation
open Cells
variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X] (Y : Observation (Path A) X)
    (p : Process A)
variable [Fintype A] [MeasurableSingletonClass A]

def remainder (n : ℕ) (R : Cells (Path A)) :=
  Y.pointInfo p n - entropyOf p R + Y.alone p R

theorem remainder_grid (n : ℕ) (R : Cells (Path A)) (V : Cells X) :
    Y.remainder p n R ≤
      Y.pointInfo p n - entropyOf p (Y.read V) + entropy p.law univ (Y.read V) R := by
  have h := swap_cost p R (Y.read V)
  unfold remainder
  linarith only [h,Y.alone_read p R V]

theorem future_exterior (n m : ℕ) :
    exterior n (Grid.moved (words A m) n) := by
  intro x y h
  change block 0 m (shift n y) = block 0 m (shift n x)
  funext i
  exact (h _ (Or.inr (by dsimp [shift]; omega))).symm

theorem suffix_cost (n m : ℕ) (R : Cells (Path A)) (h : (words A n).refines R) :
    cmi p.law (words A n) (Grid.moved (words A m) n) R ≤ exteriorInfo p n := by
  refine (cmi_report _ h).trans ?_
  have e : blank (Path A) = trivialCells A := Cells.ext fun _ => blank_at _
  have v := outside_le p n (words A n) (trivialCells A) (future_exterior n m)
  rw [e,cmi]
  exact sub_le_sub_left v _

theorem joint_price {n : ℕ} {R : Cells (Path A)} (h : (words A n).refines R)
    (m : ℕ) (V : Cells X) :
    cmi p.law (words A n) ((Grid.moved (words A m) n).pair (Y.read V)) R ≤
      exteriorInfo p n + Y.remainder p (n+m) (R.pair (Grid.moved (words A m) n)) := by
  let J := Grid.moved (words A m) n
  have both := Chunk.split (A := A) n m
  have u : (words A (n+m)).refines (words A n) := both.trans (fst _ _)
  have v : (words A (n+m)).refines (R.pair J) := (u.trans h).pair (both.trans (snd _ _))
  rw [cmi_chain]
  refine add_le_add (suffix_cost p n m R h) ?_
  exact (cmi_weaken p.law ((snd _ _).trans u)).trans
    (Dictionary.MetricCode.point_remaining p Y v V)

end CutOverlaps.Observation
end

/-! Uniform entropy increments for every compact metric presentation with a measurable clock. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped Classical
namespace CutOverlaps.Phase.ScaleData
open Components Cells Angles

variable {A X I : Type*} [MeasurableSpace A] [MetricSpace X] [MeasurableSpace X]
    {f : A → Action X} {s : Presentation f I} {p : Process A}
variable (d : ScaleData s p) [CompactSpace X] [BorelSpace X]
    [Fintype A] [MeasurableSingletonClass A] [Nonempty A] [Fintype I]

theorem profile (m : ∀ n, Measurable (fun x => bits (d.scale n x))) :
    UniformProfile p s.coding d.dimension := by
  intro t gt
  obtain ⟨a,ε,ha,below,small,pay⟩ := ProfileArithmetic.choose_loss d.positive
    (show d.projected / d.χ < t from gt) (Fintype.card I)
  let B (n : ℕ) := {x | bits (d.scale n x) < n*a}
  have mB (n) : MeasurableSet (B n) := measurableSet_lt (m n) measurable_const
  have rare := Dictionary.Past.rare_events p.law mB (by
    filter_upwards [d.rate] with x hx
    filter_upwards [hx.eventually_const_lt below,eventually_gt_atTop 0] with n h pos
    change ¬ bits (d.scale n x) < n*a
    rw [mul_comm]
    exact not_lt.mpr ((lt_div_iff₀ (Nat.cast_pos.mpr pos)).mp h).le)
  have lim := s.info_limit d.meas d.inj p
  have bound := lim.eventually_lt_const (lt_add_of_pos_right _ small)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((bound.and (rare.eventually_lt_const small)).and (eventually_gt_atTop 0))
  have nn := add_nonneg d.proj_nonnegative small.le
  filter_upwards [ProfileArithmetic.choose_prefix ha nn pay (bits (1/(2*d.M)))
    (Presentation.listCost I) N] with L levels
  intro u
  obtain ⟨n,hn,ready,high⟩ := levels
  obtain ⟨⟨entry,cheap⟩,live⟩ := hN n hn
  have q : (s.observed d.meas).pointInfo p n ≤ (d.projected+ε)*n :=
    ((div_lt_iff₀ (Nat.cast_pos.mpr live)).mp entry).le
  have price : p.law.real ((B n)ᶜ)ᶜ ≤ ε := by rw [compl_compl]; exact cheap.le
  have fast : ∀ x ∈ (B n)ᶜ, s.fast n L x :=
    fun _ hx => d.fast (ready.trans (le_of_not_gt hx))
  exact (s.profile_cost p d.meas (mB n).compl fast u).trans
    ((add_le_add q (add_le_add le_rfl (mul_le_mul_of_nonneg_right price
      (by positivity)))).trans high)

end CutOverlaps.Phase.ScaleData
end

/-! The depth of the construction controls absolute continuity uniformly in every block length. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Step
open Dictionary.MetricCode.Independent
variable {A : Type*} [MeasurableSpace A] {p : Process A}
    {k l : ℕ} {μ ν : Measure (Path A)}

theorem Woven.base_control {D η : ℝ} (big : 1 ≤ D) :
    Controls p.law p.law D η := by
  intro f _ _
  exact (le_mul_of_one_le_left bot_le (ENNReal.one_le_ofReal.mpr big)).trans
    (le_add_of_nonneg_right bot_le)

theorem Woven.uniform (p : Process A) (k : ℕ) (η : ℝ) (pos : 0 < η) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ μ, Woven p k μ → Controls p.law μ D η := by
  induction k generalizing η with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro μ h
    cases h
    exact base_control le_rfl
  | succ k ih =>
    obtain ⟨D,big,u⟩ := ih _ (half_pos pos)
    have pd := zero_lt_one.trans_le big
    let ε := (η/2)/D
    have pe : 0 < ε := div_pos (half_pos pos) pd
    obtain ⟨E,large,v⟩ := ih _ (half_pos pe)
    have pl := zero_lt_one.trans_le large
    have light := div_pos (half_pos pe) pl
    obtain ⟨F,wide,w⟩ := p.one_cut (fun i : ℕ => (i:ℤ)) _ light
    have growth := one_le_mul_of_one_le_of_one_le big
      (one_le_mul_of_one_le_of_one_le large wide)
    refine ⟨_,growth,?_⟩
    intro ρ h
    cases h with
    | source => exact base_control growth
    | @join _ a b m x y =>
      letI := x.prob
      letI := y.prob
      have left := ((v a x).independent p.law).map (measurable_joinAt m)
      change Controls (glue m p.law p.law) (glue m a p.law) E (ε/2) at left
      rw [glue_joint] at left
      have first := (w m).trans left pl.le light.le (half_pos pe).le
      rw [mul_div_cancel₀ _ pl.ne',add_halves] at first
      have right := ((u b y).independent a).map measurable_swap
      rw [Measure.prod_swap,Measure.prod_swap] at right
      have final := first.trans (right.map (measurable_joinAt m)) pd.le pe.le (half_pos pos).le
      unfold ε at final
      rwa [mul_div_cancel₀ _ pd.ne',add_halves] at final

theorem Woven.uniform_ac {ι : Type*} {P : ι → Measure (Path A)}
    (h : ∀ i, Woven p k (P i)) : FamilyAC p.law P := by
  intro ε live
  obtain ⟨D,large,bound⟩ := uniform p k _ (half_pos live)
  have pd := zero_lt_one.trans_le large
  refine ⟨(ε/2)/D,div_pos (half_pos live) pd,?_⟩
  intro i E m small
  have cap := mul_le_mul_of_nonneg_left small pd.le
  rw [mul_div_cancel₀ _ pd.ne'] at cap
  exact ((bound _ (h i)).event pd.le (half_pos live).le m).trans
    ((add_le_add cap le_rfl).trans_eq (add_halves ε))

end CutOverlaps.Step
end

/-! A uniform price for recording extra coordinates when separated child cells can be distinguished. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CutOverlaps.Step
open Cells Dictionary.MetricCode

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {P Q O : Cells Ω} {γ : ℝ}

open Dictionary

variable {K : Type*} [Fintype K]

def gapTest (O Q : Cells Ω) (γ : ℝ) (x y : Ω) : Prop :=
  ∃ g : Ω → ℝ, O.Known g ∧ (∀ z, g z ∈ Icc 0 1) ∧
    γ ≤ |mean μ (Q.atPoint x) g - mean μ (Q.atPoint y) g|

def overhead (K : Type*) [Fintype K] := 1 + Natural.fee K 1

def chargeFactor (K : Type*) [Fintype K] (w : ℕ) (γ : ℝ) :=
  Natural.fee K w / reward 1 γ

omit [IsFiniteMeasure μ] in
theorem fee_nn (K : Type*) [Fintype K] (w : ℕ) : 0 ≤ Natural.fee K w :=
  Grid.list_price_nonneg (by unfold Natural.options; positivity)

theorem box_charge [IsProbabilityMeasure μ] [Nonempty Ω] (le : Q.refines P)
    (p : 0 < γ) (unit : γ ≤ 1) (X : Cells Ω) (k : Ω → K → ℤ)
    (read : ∀ x y, y ∈ X.atPoint x ↔ k y = k x) (w : ℕ)
    (cap : ∀ x y, y ∈ P.atPoint x → ∀ i, k x i ≤ k y i + (w:ℤ))
    (test : ∀ x y, y ∈ P.atPoint x → 0 < μ.real (Q.atPoint x) → 0 < μ.real (Q.atPoint y) →
      ∀ i, k y i + 1 < k x i → gapTest μ O Q γ x y) :
    entropy μ univ X P ≤ overhead K + chargeFactor K w γ * cmi μ Q O P := by
  let B := quiet μ O P Q γ
  have m : MeasurableSet B := quiet_measurable μ le
  have near : ∀ x ∈ B, ∀ y ∈ B, y ∈ P.atPoint x → ∀ i, k x i ≤ k y i + ((1:ℕ):ℤ) := by
    intro x hx y hy same i
    by_contra! h
    obtain ⟨g,known,bdd,diff⟩ := test x y same (quiet_live μ le hx p) (quiet_live μ le hy p) i h
    exact (quiet_pair μ le p unit hx hy same known bdd).not_ge diff
  have low := (Windows.box_price μ m k 1 read near).trans
    (mul_le_of_le_one_left (fee_nn K 1)
      ((measureReal_mono (μ := μ) (subset_univ B)).trans_eq probReal_univ))
  have high := Windows.box_price μ m.compl k w read (fun x _ y _ => cap x y)
  have price : μ.real Bᶜ * Natural.fee K w ≤ chargeFactor K w γ * cmi μ Q O P := by
    rw [chargeFactor,div_mul_eq_mul_div,le_div_iff₀ (reward_pos one_pos p)]
    rw [mul_comm _ (Natural.fee K w),mul_assoc,mul_comm (μ.real Bᶜ)]
    exact mul_le_mul_of_nonneg_left (quiet_price μ le p) (fee_nn K w)
  have reveal := Cells.reveal μ m X P (P.pair X) (P.fst X) (P.snd X)
  have bin := binary_bound μ _ P (flag_size m)
  rw [probReal_univ] at bin
  have nn := entropy_nonneg μ MeasurableSet.univ (flag B m) (P.pair X)
  unfold overhead
  linarith only [reveal,bin,nn,low,high,price]

end CutOverlaps.Step
end

/-! From local cell information to the mean, with no lower bound on word probabilities. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped Classical
namespace CutOverlaps.Phase.ScaleData
open Components Cells Angles

variable {A X I : Type*} [MeasurableSpace A] [MetricSpace X] [MeasurableSpace X]
    {f : A → Action X} {s : Presentation f I} {p : Process A}
variable (d : ScaleData s p) [CompactSpace X] [BorelSpace X]
    [Fintype A] [MeasurableSingletonClass A] [Nonempty A] [Fintype I]

open Dictionary.Natural

theorem metric_mean (m : ∀ n, Measurable (fun x => bits (d.scale n x))) :
    Tendsto (fun L : ℕ => entropyOf p (s.coding.cell 0 L) / L) atTop (𝓝 d.dimension) := by
  let F := fun (n : ℕ) x => fee s p n x / n
  have it (n) : Integrable (F n) p.law := (score_integrable _ _ _ _).div_const _
  have nn (n x) : 0 ≤ F n x := by
    rw [show F n x = fee s p n x / n from rfl,fee,one_score]
    exact div_nonneg
      (bits_nonneg measureReal_nonneg ((measureReal_mono (subset_univ _)).trans_eq probReal_univ))
      (Nat.cast_nonneg _)
  have point : ∀ᵐ x ∂p.law, Tendsto (fun n => F n x) atTop (𝓝 d.dimension) :=
    Information.almost_limit (fun _ => d.grid_point_lower) (fun _ => d.grid_point_upper)
  apply tendsto_order.mpr
  constructor
  · intro t lt
    filter_upwards [lower_mean it nn point lt] with L low
    exact low.trans_eq (normal p (s.coding.cell 0 L) L)
  intro t gt
  obtain ⟨u,su,ut⟩ := exists_between gt
  have small := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (entropyOf p (s.coding.cell 0 0)/(t-u)))
  filter_upwards [d.profile m u su,small,eventually_gt_atTop 0] with L bound slack pos
  have cost := (div_lt_iff₀ (sub_pos.mpr ut)).mp slack
  have base := bound 0
  rw [zero_add] at base
  apply (div_lt_iff₀ (by positivity : (0:ℝ) < L)).mpr
  linarith only [cost,base]

end CutOverlaps.Phase.ScaleData
end

/-! Sublinear information is preserved uniformly in the choice of cuts and observations.
The auxiliary flag is charged once for the entire tree. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Step
open Dictionary.MetricCode.Independent
variable {A : Type*} [MeasurableSpace A] {p : Process A}
    {k l : ℕ} {μ ν : Measure (Path A)}

open Cells Grid

variable [Fintype A] [MeasurableSingletonClass A] [Nonempty A]

theorem Woven.transfer (p : Process A) (k : ℕ) {ε : ℝ} (live : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ ν, Woven p k ν →
      ∀ R V O : Cells (Path A), (∃ H, ∃ mH : MeasurableSet H, (V.pair (flag H mH)).refines O) →
      cmi p.law (words A n) V R ≤ δ*n → cmi ν (words A n) O R ≤ ε*n := by
  let P := {ν : Measure (Path A) // Woven p k ν}
  letI (i : P) : IsProbabilityMeasure i.val := i.property.prob
  have ac : FamilyAC p.law (fun i : P => i.val) := Woven.uniform_ac (fun i => i.property)
  let B := symbolBits (Fintype.card A)
  have nn : 0 ≤ B := div_nonneg (Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ Fintype.card A from Fintype.card_pos))) log_two_pos.le
  let η := (ε/2)/(B+1)
  have pos : 0 < η := by unfold η; positivity
  have cheap : η*B < ε/2 := by
    have base : η*(B+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
    linarith only [base,pos]
  obtain ⟨D,pd,small⟩ := Signal.cutoff ac pos
  let δ := (ε/2)/D
  have e : D*δ = ε/2 := mul_div_cancel₀ _ pd.ne'
  let c := D*(1/Real.log 2) + 1/Real.log 2 + 1
  refine ⟨δ,div_pos (half_pos live) pd,?_⟩
  filter_upwards [Signal.line cheap c] with n slack
  rintro ν h R V O ⟨H,mH,read⟩ low
  let i : P := ⟨ν,h⟩
  letI := h.prob
  have high := Signal.truncate (ac.ac i) pd.le (small i) Fintype.card_pos
    (First.spellings (show (words A n).refines (words A n) from fun _ => Subset.rfl) R) V
  rw [First.bit_count] at high
  have seen := cmi_right ν (X := words A n) ((R.snd _).trans read)
  rw [cmi_chain,cmi_symm ν (words A n) (flag H mH)] at seen
  have one := (cmi_le_entropy ν (flag H mH) (words A n) (R.pair V)).trans
    (binary_bound ν _ (R.pair V) (flag_size mH))
  rw [probReal_univ] at one
  dsimp only [i] at high
  unfold c B at slack
  linarith only [one,seen,high,slack,mul_le_mul_of_nonneg_left low pd.le,
    congrArg (· * (n:ℝ)) e]

end CutOverlaps.Step
end

/-! Overlapping windows of the same test observation are charged at most their multiplicity. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CutOverlaps.Step
open Cells Dictionary.MetricCode

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {P Q O : Cells Ω} {γ : ℝ}

open Finset

variable {W : Cells Ω} (R : ℕ → Cells Ω)
  (nest : ∀ {i j}, i ≤ j → (R j).refines (R i)) (read : ∀ i, W.refines (R i))

include nest read in
theorem overlap (O : Cells Ω) (k d : ℕ) :
    ∑ i ∈ range k, cmi μ (R (i+d)) O (R i) ≤ d * cmi μ W O (R 0) := by
  have total (i d : ℕ) :
      ∑ j ∈ range d, cmi μ (R (i+j+1)) O (R (i+j)) = cmi μ (R (i+d)) O (R i) := by
    simpa only [Nat.add_zero,←Nat.add_assoc] using
      tree_information μ O (fun j => R (i+j)) d (fun j _ => nest (by omega))
  rw [← show ∑ i ∈ range k, ∑ j ∈ range d, cmi μ (R (i+j+1)) O (R (i+j)) =
    ∑ i ∈ range k, cmi μ (R (i+d)) O (R i) from
      Finset.sum_congr rfl (fun i _ => total i d),sum_comm]
  have each (j : ℕ) :
      ∑ i ∈ range k, cmi μ (R (i+j+1)) O (R (i+j)) ≤ cmi μ W O (R 0) := by
    simp_rw [Nat.add_comm _ j]
    rw [total]
    have h := cmi_given (X := W) (Y := O) (R := R 0) (F := R j) μ
      ((Cells.snd _ _).trans (read j))
    rw [Cells.pair_comm,absorbed (nest (Nat.zero_le j))] at h
    exact (cmi_weaken μ ((Cells.snd _ _).trans (read _))).trans h
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    sum_le_sum (s := range d) (fun j _ => each j)

include nest read in
theorem windows (O : Cells Ω) (k d : ℕ) {a c : ℝ} (nn : 0 ≤ c)
    (step : ∀ i < k, entropy μ univ (R (i+1)) (R i) ≤
      a + c * cmi μ (R (i+d)) O (R i)) :
    entropy μ univ (R k) (R 0) ≤ k*a + c*d*cmi μ W O (R 0) := by
  have u := sum_le_sum (s := range k) fun i hi => step i (mem_range.mp hi)
  rw [tree_cost μ R k (fun i _ => nest (by omega)),sum_add_distrib,sum_const,card_range,
    nsmul_eq_mul,←Finset.mul_sum] at u
  rw [mul_assoc c]
  exact u.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (overlap μ R nest read O k d) nn))

end CutOverlaps.Step
end
