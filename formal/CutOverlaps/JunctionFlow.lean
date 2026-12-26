import CutOverlaps.JunctionSampling

/-! An off-centre likelihood at a nonroot state is either one or the rank of a higher peak. A union bound over all permitted positions suffices. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

structure Crossings {n : ℕ} (s : Schedule n) (α : ℕ → ℝ) (j : ℕ)
    {d : Tile X Y} (c : Center d) where
  event : ∀ i, Fin (2 * s.radius i) → Set (X × Y)
  price : ∀ i, j < i → ∀ a, d.base (event i a) ≤ ENNReal.ofReal (α i / α j)
  read : ∀ i, j < i → ∀ a, Slab d.base d.k (event i a) (s.N i)
  cover : ∀ᵐ z ∂d.base, z ∉ c.event → d.k z ≠ 1 → ∃ i > j, ∃ a, z ∈ event i a

namespace Crossings
variable {n j : ℕ} {s : Schedule n} {α : ℕ → ℝ}
variable {d : Tile X Y} {c : Center d}
variable (u : Crossings s α j c)
include u

theorem group (pos : ∀ i, 0 < α i) (i : ℕ) (hi : j < i) :
    ∫⁻ z in ⋃ a, u.event i a, squareCost (d.k z) ∂d.base ≤
      ENNReal.ofReal (s.fee i * α i / α j) := by
  haveI : NeZero (s.N i) := ⟨(s.size i).ne'⟩
  refine (lintegral_iUnion_le _ _).trans ((ENNReal.tsum_le_tsum (fun a =>
    (u.read i hi a).second.trans (mul_le_mul_left (u.price i hi a) _))).trans_eq ?_)
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    ←ENNReal.ofReal_mul (div_nonneg (pos i).le (pos j).le),←ENNReal.ofReal_nsmul,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,Schedule.fee]
  congr 1
  ring

theorem cost_bound {Φ : ℝ → ℝ} {ε : ℝ} (choice : Spaced s Φ ε α) :
    ∫⁻ z in c.eventᶜ, squareCost (d.k z) ∂d.base ≤
      d.base c.eventᶜ + ENNReal.ofReal (allowance n j) := by
  let B := {z | d.k z = 1} ∩ c.eventᶜ
  let U := ⋃ k : ℕ, ⋃ a, u.event (j+1+k) a
  have hB : MeasurableSet B := (measurableSet_eq_fun d.k_m measurable_const).inter c.known.compl
  have sub : c.eventᶜ ≤ᵐ[d.base] (B ∪ U : Set (X × Y)) := by
    filter_upwards [u.cover] with z hz
    intro hn
    by_cases eq : d.k z = 1
    · exact Or.inl ⟨eq,hn⟩
    obtain ⟨i,hi,a,ha⟩ := hz hn eq
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
    exact Or.inr (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨a,ha⟩⟩)
  refine (lintegral_mono' (Measure.restrict_mono_ae sub) le_rfl).trans
    ((lintegral_union_le _ _ _).trans (add_le_add ?_ ?_))
  · have e : ∫⁻ z in B, squareCost (d.k z) ∂d.base = ∫⁻ _ in B, (1:ℝ≥0∞) ∂d.base := by
      exact lintegral_congr_ae ((ae_restrict_mem hB).mono fun z hz =>
        (congrArg squareCost (show d.k z = 1 from hz.1)).trans cost_one)
    rw [e,setLIntegral_const,one_mul]
    exact measure_mono inter_subset_right
  · exact (lintegral_iUnion_le _ _).trans ((ENNReal.tsum_le_tsum
      (fun k => u.group choice.pos (j+1+k) (by omega))).trans (choice.other j))

end Crossings

end CutOverlaps.History.Tail
end

/-! The root contribution is localized using finitely many adjacent nonroot visits. No distributional independence between the overlapping peaks is used here. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

structure RootCrossings (d : Tile X Y) (p : ℝ) (R : ℕ) (B : ℝ) where
  event : Fin (2*R) → Set (X × Y)
  rare : ∀ i, d.base (event i) ≤ ENNReal.ofReal ((1-p)/p)
  cover : ∀ᵐ z ∂d.base, d.k z ≠ 1 → ∃ i, z ∈ event i
  cap : ∀ᵐ z ∂d.base, d.k z ≤ B
  positive : 1 ≤ B

def rootCost (R : ℕ) (B : ℝ) := 4 * R * B^2

theorem rootCost_nn (R : ℕ) (B : ℝ) : 0 ≤ rootCost R B := by
  unfold rootCost
  positivity

namespace RootCrossings
variable {d : Tile X Y} {p B : ℝ} {R : ℕ} (a : RootCrossings d p R B)
include a

theorem error (p₀ : 3/4 ≤ p) (p₁ : p ≤ 1) :
    d.error ≤ ENNReal.ofReal (rootCost R B * (1-p)) := by
  let D := {z | d.k z ≠ 1}
  have md : MeasurableSet D := (measurableSet_eq_fun d.k_m measurable_const).compl
  have sub : D ≤ᵐ[d.base] (⋃ i, a.event i : Set (X × Y)) := by
    filter_upwards [a.cover] with z hz
    exact fun h => mem_iUnion.mpr (hz h)
  have pos : 0 ≤ 1-p := sub_nonneg.mpr p₁
  have price : (1-p)/p ≤ 2 * (1-p) := by
    apply (div_le_iff₀ ((by norm_num : (0:ℝ)<3/4).trans_le p₀)).mpr
    nlinarith only [pos,mul_le_mul_of_nonneg_left p₀ pos]
  have mass : d.base D ≤ ENNReal.ofReal ((2*R:ℕ) * (2*(1-p):ℝ)) := by
    refine (measure_mono_ae sub).trans ((measure_iUnion_le _).trans ?_)
    refine (ENNReal.tsum_le_tsum (fun i => (a.rare i).trans
      (ENNReal.ofReal_le_ofReal price))).trans_eq ?_
    rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      ←ENNReal.ofReal_nsmul,nsmul_eq_mul]
  have e : d.error = ∫⁻ z in D, squareCost (d.k z - 1) ∂d.base := by
    rw [←lintegral_indicator md]
    apply lintegral_congr
    intro z
    by_cases h : z ∈ D
    · exact (Set.indicator_of_mem h (fun x => squareCost (d.k x - 1))).symm
    have eq : d.k z = 1 := not_not.mp h
    rw [Set.indicator_of_notMem h]
    simp only [eq,sub_self,cost_zero]
  have b : ∀ᵐ z ∂d.base.restrict D, squareCost (d.k z - 1) ≤ ENNReal.ofReal (B^2) := by
    filter_upwards [ae_restrict_of_ae a.cap] with z hz
    apply ENNReal.ofReal_le_ofReal
    rw [←sq_abs (d.k z-1)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
      ⟨by linarith only [a.positive,d.k_nonneg z],by linarith only [hz]⟩) 2
  rw [e]
  refine (lintegral_mono_ae b).trans ?_
  rw [setLIntegral_const]
  refine (mul_le_mul_right mass _).trans_eq ?_
  rw [←ENNReal.ofReal_mul (sq_nonneg _),Nat.cast_mul,Nat.cast_ofNat,rootCost]
  congr 1
  ring

end RootCrossings

theorem tiny_root (n R : ℕ) (B : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ ε ≤ scale n ∧ ε ≤ e ∧ rootCost R B * ε ≤ scale n := by
  have p : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  exact (p.and ((tends_right.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/4))).and
    ((tends_right.eventually (ge_mem_nhds (scale_pos n))).and
      ((tends_right.eventually (ge_mem_nhds he)).and (linear_fee _ (scale_pos n)))))).exists

end CutOverlaps.History.Tail
end

/-! Once the individual cyclic ranks and the missed-centre probability are read from the cut, the total exceptional second moment is at most 182/(n+1). -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

structure Sample (n : ℕ) (m : Mixture X Y ℕ) (Φ : ℝ → ℝ) where
  s : Schedule n
  α : ℕ → ℝ
  ε : ℝ
  choice : Spaced s Φ ε α
  tiny : ε ≤ 1/4
  small : ε ≤ scale n
  mass : m.π = probabilities α
  R : ℕ
  B : ℝ
  root_price : rootCost R B * ε ≤ scale n
  root : RootCrossings (m.tile 0) (m.π 0) R B
  c : ∀ j, Center (m.tile (j+1))
  central : ∀ j, Slab (m.tile (j+1)).base (m.tile (j+1)).k (c j).event (s.N j)
  higher : ∀ j, Crossings s α j (c j)
  missed : ∑' j, (m.tile (j+1)).base (c j).eventᶜ ≤ ENNReal.ofReal (scale n)

namespace Sample
variable {n : ℕ} {m : Mixture X Y ℕ} {Φ : ℝ → ℝ}
variable (u : Sample n m Φ)

theorem positive_mass (j : ℕ) : m.π (j+1) = u.α j := by rw [u.mass]; rfl

def levels : Levels m where
  c := u.c
  cap := u.s.cap
  large := u.s.cap_ge
  mass j := (u.positive_mass j).trans_le (u.choice.quarter j)
  bound j := (u.central j).upper
  size j := Digit.c (u.s.N j) ^ 2
  input j _ ht := (u.central j).input (u.s.size j) (m.tile (j+1)).k_m ht
  price := allowance n
  pay j := (allowance_pos n j).le
  sparse i := by
    simp only [u.positive_mass]
    exact u.choice.sparse i

include u in
theorem root_bound : (m.tile 0).error ≤ ENNReal.ofReal (scale n) := by
  have low : 3/4 ≤ m.π 0 := by rw [u.mass]; exact u.choice.root_large u.tiny
  have high : m.π 0 ≤ 1 := by rw [u.mass]; exact u.choice.root_upper
  refine (u.root.error low high).trans (ENNReal.ofReal_le_ofReal ?_)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (rootCost_nn _ _)) u.root_price
  rw [u.mass]
  linarith only [u.choice.root_lower]

theorem crossing_bound : ∑' i, u.levels.spent i ≤
    ENNReal.ofReal (scale n) + ENNReal.ofReal (scale n) := by
  refine (ENNReal.tsum_le_tsum (fun j => (u.higher j).cost_bound u.choice)).trans ?_
  rw [ENNReal.tsum_add,allowance_sum]
  exact add_le_add_left u.missed _

theorem total : u.levels.budget ≤ 182 * ENNReal.ofReal (scale n) := by
  have gap : squareCost (1-m.π 0) ≤ ENNReal.ofReal (scale n) := by
    rw [u.mass]; exact u.choice.gap u.small
  have mis : (1-m.weight 0 ^ 2) ≤ 2 * ENNReal.ofReal (scale n) := by
    rw [Mixture.weight,u.mass]; exact u.choice.mismatch u.tiny u.small
  refine (add_le_add (add_le_add (mul_le_mul_right u.root_bound 144)
    (mul_le_mul_right gap 4)) (add_le_add mis (mul_le_mul_right u.crossing_bound 16))).trans_eq ?_
  ring

theorem finite : u.levels.budget ≠ ∞ := ne_top_of_le_ne_top (by finiteness) u.total

theorem height (j : ℕ) : u.levels.height j = u.s.cap j / u.α j := by
  rw [Levels.height,u.positive_mass]
  rfl

theorem powers : u.levels.tariff (fun x => x ^ powerIndex n) ≤ ENNReal.ofReal (scale n) := by
  simp only [Levels.tariff,u.positive_mass,u.height]
  exact u.choice.powers

theorem young : u.levels.tariff (fun x => Φ (zoom n * x)) ≤ ENNReal.ofReal (scale n) := by
  simp only [Levels.tariff,u.positive_mass,u.height]
  exact u.choice.young

end Sample

end CutOverlaps.History.Tail
end

/-! From the finite rank events to the sharp pathwise criterion and the two small information budgets. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

namespace Sample
variable {n : ℕ} {m : Mixture X Y ℕ} {Φ : ℝ → ℝ}
variable (u : Sample n m Φ)

theorem fixed : Tendsto u.levels.peaks.charge atTop (𝓝 (1/4)) := by
  have t := ((Digit.ratio_limit.comp u.s.grow).pow 2).add (allowance_zero n)
  rw [add_zero,show ((1:ℝ)/2)^2 = 1/4 by norm_num] at t
  exact t

theorem bound (j : ℕ) : u.levels.peaks.charge j ≤ capSize n := by
  obtain ⟨lo,_,hi⟩ := Digit.ratio (u.s.size j)
  have a : √(n+1:ℝ) ≤ √(u.s.N j:ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast u.s.wide j)
  have b := one_div_le_one_div_of_le (by positivity : 0 < √(n+1:ℝ)) a
  exact add_le_add (pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 1 / 2).trans lo)
    (hi.trans (add_le_add_right b _)) 2) (allowance_le n j)

end Sample

open Junction MobiusOverlaps.Cuts CommonStates.Process
variable {A : Type*} [MeasurableSpace A]
variable {m : ℕ → Mixture (Stream A) (Stream A) ℕ} {Φ : ℝ → ℝ}

namespace Sample
variable (v : ∀ n, Sample n (m n) Φ)

def charges : Charges m Φ where
  r n := (v n).levels
  finite n := (v n).finite
  small := by
    have t := ENNReal.Tendsto.const_mul (a := 182) shrinks (Or.inr (by finiteness))
    rw [mul_zero] at t
    exact tendsto_nhds_bot_mono' t (fun n => (v n).total)
  fixed n := (v n).fixed
  cap := capSize
  bound n := (v n).bound
  sharp := capSize_zero
  powers := tendsto_nhds_bot_mono' shrinks (fun n => (v n).powers)
  young := tendsto_nhds_bot_mono' shrinks (fun n => (v n).young)

include v

theorem root_limit : Tendsto (fun n => (m n).π 0) atTop (𝓝 1) := by
  have t := (tendsto_const_nhds (x := (1:ℝ))).sub scale_zero
  rw [sub_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le t tendsto_const_nhds ?_ ?_
  · intro n
    dsimp only
    rw [(v n).mass]
    exact (sub_le_sub_left (v n).small 1).trans (v n).choice.root_lower
  · intro n
    dsimp only
    rw [(v n).mass]
    exact (v n).choice.root_upper

theorem duration_limit :
    Tendsto (fun n => ∑' j, ((v n).s.radius j : ℝ) * (m n).π (j+1)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds scale_zero ?_ ?_
  · exact fun n => tsum_nonneg (fun _ => mul_nonneg (Nat.cast_nonneg _) ((m n).positive _).le)
  · intro n
    simp only [(v n).positive_mass]
    exact (v n).choice.duration.2

theorem entropy_limit :
    Tendsto (fun n => ∑' j, Real.negMulLog ((m n).π j)) atTop (𝓝 0) := by
  have t := (Real.continuous_negMulLog.continuousAt.tendsto.comp (root_limit v)).add scale_zero
  rw [Real.negMulLog_one,add_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t ?_ ?_
  · intro n
    apply tsum_nonneg
    intro j
    refine Real.negMulLog_nonneg ((m n).positive j).le ?_
    rw [(v n).mass]
    cases j with
    | zero => exact (v n).choice.root_upper
    | succ i => exact ((v n).choice.quarter i).trans (by norm_num)
  · intro n
    dsimp only
    change _ ≤ Real.negMulLog ((m n).π 0) + _
    rw [(v n).mass]
    exact (v n).choice.entropy_bound

end Sample

end CutOverlaps.History.Tail
end

/-! A proper parent map suffices for the radius rule. No growth estimate for the number of states at a given depth is needed. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

structure Tree where
  edge : ℕ → ℕ → Prop
  refl : ∀ i, edge i i
  symm : Symmetric edge
  up : ℕ → ℕ
  root : up 0 = 0
  shorter : ∀ i, up (i+1) ≤ i
  proper : Tendsto up atTop atTop
  attached : ∀ i, edge i (up i)

namespace Tree
variable (t : Tree)

theorem down (i : ℕ) : t.up i ≤ i := by
  cases i with
  | zero => exact le_of_eq t.root
  | succ j => exact (t.shorter j).trans (Nat.le_succ j)

theorem steps (i k : ℕ) : t.up^[k] i ≤ i := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact (t.down _).trans ih

theorem lower (j : ℕ) {k : ℕ} (p : 0 < k) : t.up^[k] (j+1) ≤ j := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [Function.iterate_succ_apply]
  exact (t.steps _ _).trans (t.shorter j)

def free (j b : ℕ) := ∀ k < b, b ≤ t.up^[k] (j+1)
def reach (j : ℕ) := Nat.findGreatest (t.free j) (j+1)

theorem reach_free (j : ℕ) : t.free j (t.reach j) := by
  exact Nat.findGreatest_spec (Nat.zero_le _) (show t.free j 0 from fun _ h => (Nat.not_lt_zero _ h).elim)

theorem reach_top : Tendsto t.reach atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  have v : ∀ᶠ j in atTop, t.free j b := by
    apply (eventually_all_finite (finite_Iio b)).mpr
    intro k _
    exact ((t.proper.iterate k).comp (tendsto_add_atTop_nat 1)).eventually (eventually_ge_atTop b)
  filter_upwards [v,eventually_ge_atTop b] with j hj bnd
  exact Nat.le_findGreatest (bnd.trans (Nat.le_succ j)) hj

def radius (n j : ℕ) := max (n+1) (t.reach j)

theorem radius_top (n : ℕ) : Tendsto (t.radius n) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_max_right _ _) t.reach_top

theorem radius_ge (n j : ℕ) : n+1 ≤ t.radius n j := le_max_left _ _
theorem radius_pos (n j : ℕ) : 0 < t.radius n j := (Nat.succ_pos _).trans_le (t.radius_ge n j)

theorem nearby {n j k : ℕ} (hk : k < t.radius n j) :
    t.radius n j ≤ max (n+1) (t.up^[k] (j+1)) := by
  rcases le_total (t.reach j) (n+1) with h | h
  · rw [radius,max_eq_left h]
    exact le_max_left _ _
  · rw [radius,max_eq_right h] at hk ⊢
    exact (t.reach_free j k hk).trans (le_max_right _ _)

theorem root_radius {n j k : ℕ} (hk : k < t.radius n j) (atRoot : t.up^[k] (j+1) = 0) :
    t.radius n j = n+1 := by
  have h := t.nearby hk
  rw [atRoot,max_eq_left (Nat.zero_le _)] at h
  exact le_antisymm h (t.radius_ge n j)

def through (n i : ℕ) := {j | ∃ k < t.radius n j, t.up^[k] (j+1) = i}

theorem through_finite (n i : ℕ) : (t.through n i).Finite := by
  have step (k : ℕ) : {j | t.up^[k] (j+1) = i}.Finite := by
    obtain ⟨b,hb⟩ := eventually_atTop.mp (((t.proper.iterate k).comp
      (tendsto_add_atTop_nat 1)).eventually (eventually_gt_atTop i))
    exact (finite_Iio b).subset (fun j hj => lt_of_not_ge fun h => (hb j h).ne hj.symm)
  refine ((finite_Iio (max (n+1) i)).biUnion (fun k _ => step k)).subset ?_
  rintro j ⟨k,hk,rfl⟩
  exact mem_iUnion₂.mpr ⟨k,hk.trans_le (t.nearby hk),rfl⟩

end Tree

end CutOverlaps.History.Tail
end

/-! The failure probabilities are chosen against finitely many affected peaks per state. The root constraint is met by taking its mass sufficiently close to one. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

namespace Tree
variable (t : Tree)

def unitPrice (n j : ℕ) := allowance n j / (2 * t.radius n j)

theorem unitPrice_pos (n j : ℕ) : 0 < t.unitPrice n j := by
  have h := t.radius_pos n j
  exact div_pos (allowance_pos n j) (by positivity)

theorem unitPrice_sum (n j : ℕ) :
    (2 * (t.radius n j : ℝ)) * t.unitPrice n j = allowance n j := by
  have h := t.radius_pos n j
  rw [unitPrice,mul_div_cancel₀ _ (by positivity)]

theorem choose_error (n i : ℕ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/2 ∧ ∀ j ∈ t.through n i, d ≤ t.unitPrice n j := by
  have limits : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ j ∈ t.through n i, d ≤ t.unitPrice n j :=
    (eventually_all_finite (t.through_finite n i)).mpr fun j _ =>
      tends_right.eventually (ge_mem_nhds (t.unitPrice_pos n j))
  exact ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    ((tends_right.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))).and limits)).exists

def error (n i : ℕ) := (t.choose_error n i).choose

theorem error_pos (n i : ℕ) : 0 < t.error n i := (t.choose_error n i).choose_spec.1
theorem error_half (n i : ℕ) : t.error n i ≤ 1/2 := (t.choose_error n i).choose_spec.2.1

theorem on_leg {n j k : ℕ} (hk : k < t.radius n j) :
    t.error n (t.up^[k] (j+1)) ≤ t.unitPrice n j :=
  (t.choose_error n _).choose_spec.2.2 j ⟨k,hk,rfl⟩

def schedule (n : ℕ) {b : ℕ} (hb : 1 < b) : Schedule n where
  N j := b ^ t.radius n j
  wide j := (t.radius_ge n j).trans (Nat.lt_pow_self hb).le
  grow := (tendsto_pow_atTop_atTop_of_one_lt hb).comp (t.radius_top n)
  radius := t.radius n
  δ j := t.error n (j+1)
  possible j := t.error_pos n (j+1)

end Tree

structure Weights (t : Tree) (n b : ℕ) (Φ : ℝ → ℝ) where
  base : 1 < b
  ε : ℝ
  α : ℕ → ℝ
  choice : Spaced (t.schedule n base) Φ ε α
  tiny : ε ≤ 1/4
  small : ε ≤ scale n
  loop : ε ≤ t.error n 0 / 2
  root : rootCost (n+1) ((b:ℝ)^(n+1)) * ε ≤ scale n

theorem Tree.weights (t : Tree) (n : ℕ) {b : ℕ} (hb : 1 < b)
    {Φ : ℝ → ℝ} (h : Young Φ) : Nonempty (Weights t n b Φ) := by
  obtain ⟨e,pos,a,c,d,r⟩ := tiny_root n (n+1) ((b:ℝ)^(n+1)) (half_pos (t.error_pos n 0))
  obtain ⟨α,choice⟩ := (t.schedule n hb).select h pos
  exact ⟨⟨hb,e,α,choice,a,c,d,r⟩⟩

end CutOverlaps.History.Tail
end

/-! Symmetric off-diagonal flow. Use the prescribed parent mass on tree edges and a strictly positive small mass on every other edge. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

namespace Weights
variable {t : Tree} {n b : ℕ} {Φ : ℝ → ℝ} (w : Weights t n b Φ)

abbrev π := probabilities w.α
theorem pos (i : ℕ) : 0 < w.π i := w.choice.all_positive w.tiny i
theorem prob (i : ℕ) : w.π i ≤ 1 := by
  cases i with
  | zero => exact w.choice.root_upper
  | succ j => exact (w.choice.quarter j).trans (by norm_num)

def quota (i : ℕ) := t.error n i * w.π i / 3
def parentFlow (i : ℕ) := (1 - t.error n i) * w.π i
def downFlow (i j : ℕ) :=
  if j = t.up i then w.parentFlow i else if t.edge i j then w.quota i * w.π j else 0

theorem quota_pos (i : ℕ) : 0 < w.quota i :=
  div_pos (mul_pos (t.error_pos _ _) (w.pos _)) (by norm_num)

theorem parent_pos (i : ℕ) : 0 < w.parentFlow i :=
  mul_pos (sub_pos.mpr ((t.error_half _ _).trans_lt (by norm_num))) (w.pos _)

theorem down_nn (i j : ℕ) : 0 ≤ w.downFlow i j := by
  unfold downFlow
  split_ifs
  · exact (w.parent_pos _).le
  · exact (mul_pos (w.quota_pos _) (w.pos _)).le
  exact le_rfl

theorem down_edge (i j : ℕ) : 0 < w.downFlow i j ↔ t.edge i j := by
  unfold downFlow
  split_ifs with h g
  · exact iff_of_true (w.parent_pos i) (h ▸ t.attached i)
  · exact iff_of_true (mul_pos (w.quota_pos _) (w.pos _)) g
  exact iff_of_false (lt_irrefl _) g

theorem down_le (i j : ℕ) : w.downFlow i j ≤ w.π i := by
  unfold downFlow
  split_ifs
  · exact mul_le_of_le_one_left (w.pos _).le (sub_le_self _ (t.error_pos _ _).le)
  · refine (mul_le_of_le_one_right (w.quota_pos i).le (w.prob _)).trans ?_
    unfold quota
    nlinarith only [w.pos i,mul_le_mul_of_nonneg_right (t.error_half n i) (w.pos i).le]
  exact (w.pos _).le

theorem down_charge (i j : ℕ) : w.downFlow i j ≤
    (if j = t.up i then w.parentFlow i else 0) + w.quota i * w.π j := by
  have p := (mul_pos (w.quota_pos i) (w.pos j)).le
  unfold downFlow
  split_ifs
  · exact le_add_of_nonneg_right p
  · simp
  simpa using p

def off (i j : ℕ) :=
  if j < i then w.downFlow i j else if i < j then w.downFlow j i else 0

theorem off_lower {i j : ℕ} (h : j < i) : w.off i j = w.downFlow i j := if_pos h
theorem off_upper {i j : ℕ} (h : i < j) : w.off i j = w.downFlow j i := by
  rw [off,if_neg h.not_gt,if_pos h]
theorem self (i : ℕ) : w.off i i = 0 := by simp [off]

theorem symmetry (i j : ℕ) : w.off i j = w.off j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [w.off_upper h,w.off_lower h]
  · rfl
  rw [w.off_upper h,w.off_lower h]

theorem nonnegative (i j : ℕ) : 0 ≤ w.off i j := by
  unfold off
  split_ifs
  · exact w.down_nn _ _
  · exact w.down_nn _ _
  exact le_rfl

theorem off_edge {i j : ℕ} (ne : i ≠ j) : 0 < w.off i j ↔ t.edge i j := by
  rcases ne.lt_or_gt with h | h
  · rw [w.off_upper h,w.down_edge]
    exact ⟨fun g => t.symm g,fun g => t.symm g⟩
  rw [w.off_lower h,w.down_edge]

end Weights

end CutOverlaps.History.Tail
end

/-! Control the lower and upper parts of every row separately. The resulting deficit is strictly positive on every loop, including the root. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

namespace Weights
variable {t : Tree} {n b : ℕ} {Φ : ℝ → ℝ} (w : Weights t n b Φ)

theorem right (i : ℕ) : Summable (fun k => w.off i (k+(i+1))) ∧
    ∑' k, w.off i (k+(i+1)) ≤ ∑' k, w.π (k+(i+1)) := by
  have h : ∀ k, w.off i (k+(i+1)) ≤ w.π (k+(i+1)) := by
    intro k
    rw [w.off_upper (by omega)]
    exact w.down_le _ _
  have a := (summable_nat_add_iff (i+1)).mpr w.choice.series
  have r := Summable.of_nonneg_of_le (fun _ => w.nonnegative _ _) h a
  exact ⟨r,r.tsum_le_tsum h a⟩

theorem off_summable (i : ℕ) : Summable (w.off i) :=
  (summable_nat_add_iff (i+1)).mp (w.right i).1

theorem left (j : ℕ) : ∑ i ∈ Finset.range (j+1), w.off (j+1) i ≤
    w.parentFlow (j+1) + w.quota (j+1) := by
  have bound : ∀ i ∈ Finset.range (j+1), w.off (j+1) i ≤
      (if i = t.up (j+1) then w.parentFlow (j+1) else 0) + w.quota (j+1) * w.π i := by
    intro i hi
    rw [w.off_lower (Finset.mem_range.mp hi)]
    exact w.down_charge _ _
  refine (Finset.sum_le_sum bound).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_range.mpr
    (show t.up (j+1) < j+1 from Nat.lt_succ_of_le (t.shorter j))),←Finset.mul_sum]
  have h := w.choice.series.sum_le_tsum (Finset.range (j+1)) (fun _ _ => (w.pos _).le)
  rw [w.choice.normalized] at h
  exact add_le_add_right (mul_le_of_le_one_right (w.quota_pos _).le h) _

theorem outgoing (i : ℕ) : ∑' j, w.off i j =
    ∑ j ∈ Finset.range i, w.off i j + ∑' k, w.off i (k+(i+1)) := by
  rw [←(w.off_summable i).sum_add_tsum_nat_add (i+1),Finset.sum_range_succ,w.self,add_zero]

theorem at_root : ∑' j, w.off 0 j ≤ w.ε := by
  rw [w.outgoing,Finset.range_zero,Finset.sum_empty,zero_add]
  exact (w.right 0).2.trans w.choice.mass.2

theorem beyond (j : ℕ) : ∑' k, w.off (j+1) (k+(j+1+1)) ≤ w.quota (j+1) := by
  refine (w.right (j+1)).2.trans ?_
  have e : (fun k => w.π (k+(j+1+1))) = (fun k => w.α (j+1+k)) := by
    ext k
    rw [show k+(j+1+1) = j+1+k+1 by omega]
    rfl
  rw [e]
  exact w.choice.children j

theorem deficit (i : ℕ) : ∑' j, w.off i j < w.π i := by
  cases i with
  | zero => exact w.at_root.trans_lt (w.tiny.trans_lt
      ((by norm_num : (1:ℝ)/4 < 3/4).trans_le (w.choice.root_large w.tiny)))
  | succ j =>
    rw [w.outgoing]
    refine (add_le_add (w.left j) (w.beyond j)).trans_lt ?_
    have h := w.quota_pos (j+1)
    unfold parentFlow quota
    unfold quota at h
    linarith only [h]

end Weights

end CutOverlaps.History.Tail
end
