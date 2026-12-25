import CutOverlaps.AngleCosts
import CutOverlaps.CellsKnown
import CutOverlaps.RotationBudget
import CutOverlaps.ShortLists
import CutOverlaps.TileBounds

/-! A shortest list of intervals covering their marked left endpoints
has overlap at most two. No enlargement or assumption on longer runs
is needed in the subsequent charge. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare


def run (L : ℕ → ℕ) (i : ℕ) := Finset.Ico i (i + L i)

def hits (L : ℕ → ℕ) (s : Finset ℕ) (j : ℕ) :=
  s.filter fun i => j ∈ run L i

theorem thin (L : ℕ → ℕ) (s : Finset ℕ) (pos : ∀ i ∈ s, 0 < L i) :
    ∃ t ⊆ s, (∀ j ∈ s, ∃ i ∈ t, j ∈ run L i) ∧ ∀ j, (hits L t j).card ≤ 2 := by
  let cover := fun t : Finset ℕ => ∀ j ∈ s, ∃ i ∈ t, j ∈ run L i
  let family := s.powerset.filter cover
  have start : s ∈ family := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,?_⟩
    exact fun j hj => ⟨j,hj,Finset.mem_Ico.mpr ⟨le_rfl,Nat.lt_add_of_pos_right (pos j hj)⟩⟩
  obtain ⟨t,ht,low⟩ := family.exists_min_image Finset.card ⟨s,start⟩
  obtain ⟨tt,all⟩ := Finset.mem_filter.mp ht
  have sub := Finset.mem_powerset.mp tt
  refine ⟨t,sub,all,?_⟩
  intro j
  rcases (hits L t j).eq_empty_or_nonempty with empty|live
  · simp [empty]
  obtain ⟨a,ha,minimal⟩ := (hits L t j).exists_min_image id live
  obtain ⟨b,hb,maximal⟩ := (hits L t j).exists_max_image (fun i => i + L i) live
  have aa := Finset.mem_filter.mp ha
  have bb := Finset.mem_filter.mp hb
  have left := Finset.mem_Ico.mp aa.2
  have right := Finset.mem_Ico.mp bb.2
  have pair : hits L t j ⊆ {a,b} := by
    intro k hk
    by_contra out
    have ht' : t.erase k ∈ family := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans sub),?_⟩
      intro x hx
      obtain ⟨i,hi,c⟩ := all x hx
      by_cases eq : i = k
      · subst i
        have lo : a ≤ k := minimal _ hk
        have hi' : k + L k ≤ b + L b := maximal _ hk
        have u := Finset.mem_Ico.mp c
        by_cases le : x ≤ j
        · refine ⟨a,Finset.mem_erase.mpr ⟨?_,aa.1⟩,Finset.mem_Ico.mpr (by omega)⟩
          exact fun e => out (by simp [e])
        refine ⟨b,Finset.mem_erase.mpr ⟨?_,bb.1⟩,Finset.mem_Ico.mpr (by omega)⟩
        exact fun e => out (by simp [e])
      exact ⟨i,Finset.mem_erase.mpr ⟨eq,hi⟩,c⟩
    have inT := (Finset.mem_filter.mp hk).1
    exact (Finset.card_erase_lt_of_mem inT).not_ge (low _ ht')
  exact (Finset.card_le_card pair).trans ((Finset.card_insert_le _ _).trans (by simp))


end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! A pathwise bound for the selected initial surprises. Each selected
interval controls its own total surprise and nothing beyond that interval. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare


theorem count_runs (L : ℕ → ℕ) (t P : Finset ℕ) (incl : ∀ i ∈ t, run L i ⊆ P)
    (g : ℕ → ℝ) :
    (∑ i ∈ t, ∑ j ∈ run L i, g j) = ∑ j ∈ P, (hits L t j).card * g j := by
  have same (i) (hi : i ∈ t) :
      (∑ j ∈ run L i, g j) = ∑ j ∈ P, if j ∈ run L i then g j else 0 := by
    rw [←Finset.sum_filter]
    have e : P.filter (fun j => j ∈ run L i) = run L i := by
      ext j
      exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h => incl i hi h))
    rw [e]
  rw [Finset.sum_congr rfl same,Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rfl

theorem charge (L : ℕ → ℕ) (s P : Finset ℕ) (J N : ℕ → ℝ)
    (j : ∀ i, 0 ≤ J i) (n : ∀ i, 0 ≤ N i) {C : ℝ} (nn : 0 ≤ C)
    (pos : ∀ i ∈ s, 0 < L i) (incl : ∀ i ∈ s, run L i ⊆ P)
    (bound : ∀ i ∈ s, (∑ k ∈ run L i, J k) ≤ C * ∑ k ∈ run L i, N k) :
    (∑ i ∈ s, J i) ≤ 2 * C * ∑ k ∈ P, N k := by
  obtain ⟨t,sub,all,mult⟩ := thin L s pos
  have inside : ∀ i ∈ t, run L i ⊆ P := fun i h => incl i (sub h)
  have start : s ⊆ P := fun i h => incl i h
    (Finset.mem_Ico.mpr ⟨le_rfl,Nat.lt_add_of_pos_right (pos i h)⟩)
  calc
    _ ≤ ∑ i ∈ t, ∑ k ∈ run L i, J k := by
      rw [count_runs L t P inside]
      refine (Finset.sum_le_sum (s := s) (g := fun i => (hits L t i).card * J i) ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg start (fun i _ _ => mul_nonneg
          (Nat.cast_nonneg _) (j i)))
      intro i hi
      obtain ⟨k,hk,cover⟩ := all i hi
      have one : 1 ≤ (hits L t i).card :=
        Finset.card_pos.mpr ⟨k,Finset.mem_filter.mpr ⟨hk,cover⟩⟩
      exact le_mul_of_one_le_left (j i) (by exact_mod_cast one)
    _ ≤ ∑ i ∈ t, C * ∑ k ∈ run L i, N k := Finset.sum_le_sum fun i hi => bound i (sub hi)
    _ ≤ _ := by
      rw [←Finset.mul_sum,count_runs L t P inside,mul_comm 2,mul_assoc,Finset.mul_sum P N 2]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast mult i) (n i)) nn


end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! A predictor with a single preferred child. Its cost bound is
uniform over arbitrary measurable restrictions of the original law. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {P Q : Cells Ω} {B D E : Set Ω} {b : ℕ}
open Components


theorem flag_price (mB : MeasurableSet B) (mE : MeasurableSet E)
    (P : Cells Ω) {ε : ℝ} (pos : 0 < ε) :
    entropy μ B (flag E mE) P ≤
      ε * μ.real B + bits (1 - tolerance ε) * μ.real (B ∩ E) := by
  have lt : tolerance ε < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos pos)
  have cut := cut_mass μ mB mE
  have p := gibbs_atom (w := μ.real (B ∩ E)) (a := μ.real B) measureReal_nonneg
    (measureReal_mono inter_subset_left) (sub_nonneg.mpr lt.le) (fun _ => sub_pos.mpr lt)
  have q := gibbs_atom (w := μ.real (B ∩ Eᶜ)) (a := μ.real B) measureReal_nonneg
    (measureReal_mono inter_subset_left) (tolerance_pos ε).le (fun _ => tolerance_pos ε)
  rw [Angles.bits_tolerance] at q
  have small := mul_le_mul_of_nonneg_left
    (measureReal_mono (μ := μ) (show B ∩ Eᶜ ⊆ B from inter_subset_left)) pos.le
  refine (entropy_mono μ mB (flag E mE)
    (show P.refines (blank Ω) from fun x => by rw [blank_at]; exact subset_univ _)).trans ?_
  rw [entropy,flag_row μ mB mE B]
  have cancel : (μ.real B * (1 - tolerance ε) - μ.real (B ∩ E)) / Real.log 2 +
      (μ.real B * tolerance ε - μ.real (B ∩ Eᶜ)) / Real.log 2 = 0 := by
    rw [←add_div,←cut]
    ring
  linarith only [p,q,small,cancel]

omit [IsFiniteMeasure μ] in
theorem deterministic (mB : MeasurableSet B)
    (pred : Set Ω → Set Ω) (exactly : ∀ x ∈ B, Q.atPoint x = pred (P.atPoint x)) :
    entropy μ B Q P = 0 := by
  have eq : EqOn (score μ B Q P) (fun _ => 0) B := by
    intro x hx
    have h : B ∩ (P.atPoint x ∩ Q.atPoint x) = B ∩ P.atPoint x := by
      refine Subset.antisymm (inter_subset_inter_right _ inter_subset_left) ?_
      intro y hy
      refine ⟨hy.1,hy.2,?_⟩
      rw [exactly x hx,←P.stable hy.2,←exactly y hy.1]
      exact Q.mem y
    simp only [score,pointCost,pair,h,sub_self]
  rw [entropy,setIntegral_congr_fun mB eq,integral_zero]

def tariff (ε : ℝ) (b : ℕ) : ℝ :=
  1 + |bits (1 - tolerance ε) + bits (1/(b:ℝ))|

theorem tariff_pos (ε : ℝ) (b : ℕ) : 0 < tariff ε b :=
  add_pos_of_pos_of_nonneg one_pos (abs_nonneg _)

theorem prediction (mB : MeasurableSet B) (mE : MeasurableSet E)
    (pred : Set Ω → Set Ω) (exactly : ∀ x ∉ E, Q.atPoint x = pred (P.atPoint x))
    (list : Lists Q P b) (hb : 0 < b) {ε : ℝ} (pos : 0 < ε) :
    entropy μ B Q P ≤ ε * μ.real B + tariff ε b * μ.real (B ∩ E) := by
  have g := Cells.gain μ mB Q P (flag E mE) (P.pair Q) (P.fst Q) (P.snd Q)
  rw [flag_on μ mB mE Q P, deterministic μ (mB.inter mE.compl) pred
    (P := P) (Q := Q) (fun x hx => exactly x hx.2)] at g
  have row := Lists.price μ list hb (mB.inter mE)
  have fl := flag_price μ mB mE P pos
  have extra : bits (1 - tolerance ε) + bits (1/(b:ℝ)) ≤ tariff ε b :=
    (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  have h := mul_le_mul_of_nonneg_right extra (measureReal_nonneg (μ := μ) (s := B ∩ E))
  linarith only [g,row,fl,h,entropy_nonneg μ mB (flag E mE) (P.pair Q)]

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! Lift a charge on parents to their incident edges. Only children
actually intersecting the parent are counted. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {P Q : Cells Ω} {B D E : Set Ω} {b : ℕ}
open Components


def carry (f : Set Ω → ℝ) (D U : Set Ω) := if (D ∩ U).Nonempty then f D else 0

omit [MeasurableSpace Ω] in
theorem carry_nonneg {f : Set Ω → ℝ} (nn : ∀ D, 0 ≤ f D) (D U : Set Ω) :
    0 ≤ carry f D U := by
  unfold carry
  split
  · exact nn _
  · exact le_rfl

omit [IsFiniteMeasure μ] in
theorem carry_eq {f : Set Ω → ℝ} {U : Set Ω} (live : 0 < μ.real (D ∩ U)) :
    carry f D U = f D := by
  refine if_pos ?_
  by_contra! e
  rw [e,measureReal_empty] at live
  exact (lt_irrefl _ live)

theorem carry_total {f : Set Ω → ℝ} (list : Lists Q P b) (nn : ∀ D, 0 ≤ f D) :
    rowFee P Q (carry f) ≤ b * ∑ D ∈ P.parts, f D := by
  rw [rowFee,Finset.mul_sum]
  refine Finset.sum_le_sum fun D hd => ?_
  obtain ⟨x,hx⟩ := P.represented hd
  obtain ⟨s,cap,inside⟩ := list x
  rw [hx] at inside
  have sub : Q.parts.filter (fun U => (D ∩ U).Nonempty) ⊆ s := by
    intro U hU
    obtain ⟨hu,x,hx⟩ := Finset.mem_filter.mp hU
    simpa only [Q.eq_of_mem hu hx.2] using inside x hx.1
  unfold carry
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card sub).trans cap) (nn D)

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! Cost of observing the original surprises on a selected subevent.
Only a single conditional surprise of that event is paid. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {P Q : Cells Ω} {B D E : Set Ω} {b : ℕ}
open Components


def surprise (P Q : Cells Ω) (x : Ω) :=
  bits (μ.real (Q.atPoint x)) - bits (μ.real (P.atPoint x))

omit [IsFiniteMeasure μ] in
theorem surprise_known (h : Q.refines P) : Q.Known (surprise μ P Q) := by
  intro x y hy
  simp only [surprise,Q.stable hy,P.stable (h x hy)]

theorem surprise_int (P Q : Cells Ω) : Integrable (surprise μ P Q) μ :=
  (Q.integrable μ (fun U => bits (μ.real U))).sub
    (P.integrable μ (fun U => bits (μ.real U)))

theorem surprise_ae (h : Q.refines P) : ∀ᵐ x ∂μ, 0 ≤ surprise μ P Q x := by
  filter_upwards [Angles.live_ae μ Q] with x live
  exact sub_nonneg.mpr (Angles.bits_mono live (measureReal_mono (h x)))

theorem shift (h : Q.refines P) (hD : D ∈ P.parts) (mB : MeasurableSet B)
    (sub : B ⊆ D) :
    (∫ x in B, surprise μ P Q x ∂μ) ≤
      entropy μ B Q P + μ.real B * (bits (μ.real B) - bits (μ.real D)) := by
  let c := bits (μ.real B) - bits (μ.real D)
  have rhs : (∫ x in B, score μ B Q P x + c ∂μ) = entropy μ B Q P + μ.real B * c := by
    rw [integral_add (score_integrable μ B Q P).integrableOn (integrable_const _),
      setIntegral_const,smul_eq_mul,entropy]
  rw [←rhs]
  refine integral_mono_ae (surprise_int μ P Q).integrableOn
    ((score_integrable μ B Q P).integrableOn.add (integrable_const _)) ?_
  filter_upwards [ae_restrict_mem mB,Angles.live_ae (μ.restrict B) Q] with x hx live
  rw [Measure.real,Measure.restrict_apply (Q.meas x),inter_comm] at live
  have one : 0 < μ.real (B ∩ Q.atPoint x) := live
  have le := Angles.bits_mono one (measureReal_mono inter_subset_right)
  rw [surprise,score,Cells.pair_comm P,absorbed h,pointCost,pointCost,
    P.eq_of_mem hD (sub hx),inter_eq_left.mpr sub]
  dsimp only [c]
  linarith only [le]

theorem cost_iff {w d : ℝ} (hw : 0 < w) (hd : 0 < d) (a : ℝ) :
    a ≤ bits w - bits d ↔ w ≤ tolerance a * d := by
  rw [le_sub_iff_add_le,←Angles.bits_shift a hd]
  refine ⟨fun le => ?_,Angles.bits_mono hw⟩
  by_contra! wrong
  have lt := Real.log_lt_log (mul_pos (tolerance_pos _) hd) wrong
  exact (not_lt.mpr le) (div_lt_div_of_pos_right (neg_lt_neg lt) log_two_pos)

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! Moving intervals of a nested finite partition. The preferred child
may be predicted using the full history up to its parent. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

structure Tree (Ω : Type*) [MeasurableSpace Ω] (b : ℕ) where
  R : ℕ → Cells Ω
  nest : ∀ i, (R (i+1)).refines (R i)
  width : 0 < b
  list : ∀ i, Lists (R (i+1)) (R i) b
  E : ℕ → Set Ω
  meas : ∀ i, MeasurableSet (E i)
  guess : ℕ → Set Ω → Set Ω
  correct : ∀ i x, x ∉ E i → (R (i+1)).atPoint x = guess i ((R i).atPoint x)

namespace Tree
variable {Ω : Type*} [MeasurableSpace Ω] {b : ℕ} (t : Tree Ω b)
    (μ : Measure Ω) [IsFiniteMeasure μ] {B D E : Set Ω}
open Components

theorem deeper (i L : ℕ) : (t.R (i+L)).refines (t.R i) := by
  induction L with
  | zero => exact fun _ => Subset.rfl
  | succ L ih => exact (t.nest (i+L)).trans ih

def miss (i : ℕ) := (t.E i).indicator (fun _ => (1:ℝ))

theorem miss_int (i : ℕ) : Integrable (t.miss i) μ :=
  (integrable_const _).indicator (t.meas i)

theorem miss_nn (i : ℕ) (x : Ω) : 0 ≤ t.miss i x :=
  indicator_nonneg (fun _ _ => zero_le_one) _

omit [IsFiniteMeasure μ] in
theorem miss_total (i : ℕ) (B : Set Ω) : (∫ x in B, t.miss i x ∂μ) = μ.real (B ∩ t.E i) := by
  rw [miss,setIntegral_indicator (t.meas i),setIntegral_const,smul_eq_mul,mul_one]

def errors (i L : ℕ) (x : Ω) := ∑ j ∈ Finset.Ico i (i+L), t.miss j x

theorem errors_int (i L : ℕ) : Integrable (t.errors i L) μ :=
  integrable_finset_sum _ fun j _ => t.miss_int μ j

theorem block_price (mB : MeasurableSet B) {ε : ℝ} (pos : 0 < ε) (i L : ℕ) :
    entropy μ B (t.R (i+L)) (t.R i) ≤
      ε * L * μ.real B + tariff ε b * (∫ x in B, t.errors i L x ∂μ) := by
  induction L with
  | zero =>
    simp only [entropy,score,absorbed (show (t.R i).refines (t.R i) from
      fun _ => Subset.rfl),sub_self,errors,Finset.Ico_self,Finset.sum_empty,integral_zero,
      Nat.cast_zero,mul_zero,zero_mul,add_zero,le_refl]
  | succ L ih =>
    have chain := slice_chain μ mB (t.R (i+L)) (t.R (i+L+1)) (t.R i)
    rw [Cells.pair_comm (t.R (i+L)),absorbed (t.nest (i+L)),Cells.pair_comm (t.R i),
      absorbed (t.deeper i L)] at chain
    have step := prediction μ mB (t.meas (i+L)) (t.guess (i+L)) (t.correct (i+L))
      (t.list (i+L)) t.width pos
    have more (x : Ω) : t.errors i (L+1) x = t.errors i L x + t.miss (i+L) x := by
      rw [errors,errors,←Nat.add_assoc,Finset.sum_Ico_succ_top (Nat.le_add_right _ _)]
    rw [←Nat.add_assoc,chain,Nat.cast_add,Nat.cast_one,funext more,
      integral_add (t.errors_int μ i L).integrableOn (t.miss_int μ (i+L)).integrableOn,
      miss_total]
    linarith only [ih,step]

end Tree

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! Large surprise on a run with too few prediction errors has
exponentially small mass, conditional on each parent. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

namespace Tree
variable {Ω : Type*} [MeasurableSpace Ω] {b : ℕ} (t : Tree Ω b)
    (μ : Measure Ω) [IsFiniteMeasure μ] {B D E : Set Ω}
open Components

def cost (i L : ℕ) := surprise μ (t.R i) (t.R (i+L))

def item (i : ℕ) := surprise μ (t.R i) (t.R (i+1))

omit [IsFiniteMeasure μ] in
theorem total (i L : ℕ) (x : Ω) :
    (∑ j ∈ Finset.Ico i (i+L), t.item μ j x) = t.cost μ i L x := by
  induction L with
  | zero => rw [Nat.add_zero,Finset.Ico_self,Finset.sum_empty,cost,Nat.add_zero,surprise,sub_self]
  | succ L ih =>
    rw [←Nat.add_assoc,Finset.sum_Ico_succ_top (Nat.le_add_right _ _),ih]
    simp only [cost,item,surprise,←Nat.add_assoc]
    ring

theorem adverse {i L : ℕ} {κ : ℝ} (pos : 0 < κ) (hD : D ∈ (t.R i).parts)
    (mB : MeasurableSet B) (sub : B ⊆ D)
    (long : ∀ x ∈ B, κ * L ≤ t.cost μ i L x)
    (dear : ∀ x ∈ B, 2 * tariff (κ/4) b * t.errors i L x ≤ t.cost μ i L x) :
    μ.real B ≤ tolerance (κ/4 * L) * μ.real D := by
  rcases (measureReal_nonneg (μ := μ) (s := B)).eq_or_lt with z|live
  · rw [←z]
    exact mul_nonneg (tolerance_pos _).le measureReal_nonneg
  apply (cost_iff live (live.trans_le (measureReal_mono sub)) _).mp
  have lower :
      (∫ x in B, κ/2 * L + tariff (κ/4) b * t.errors i L x ∂μ) ≤
        ∫ x in B, t.cost μ i L x ∂μ := by
    refine integral_mono_ae ((integrable_const _).add
      ((t.errors_int μ i L).integrableOn.const_mul _))
      (surprise_int μ _ _).integrableOn ?_
    filter_upwards [ae_restrict_mem mB] with x hx
    linarith only [long x hx,dear x hx]
  rw [integral_add (integrable_const _) ((t.errors_int μ i L).integrableOn.const_mul _),
    setIntegral_const,smul_eq_mul,integral_const_mul] at lower
  have upper := shift μ (t.deeper i L) hD mB sub
  have simple := t.block_price μ mB (ε := κ/4) (by positivity) i L
  apply le_of_mul_le_mul_left _ live
  unfold cost at lower
  linarith only [lower,upper,simple]

end Tree

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! Mark a subevent of each rejected child. A fixed fraction is
sufficient, independent of the number of splitting levels. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

namespace Tree
variable {Ω : Type*} [MeasurableSpace Ω] {b : ℕ} (t : Tree Ω b)
    (μ : Measure Ω) [IsFiniteMeasure μ] {B D E : Set Ω}
open Components

def tail (κ : ℝ) (i L : ℕ) := {x | κ * L ≤ t.cost μ i L x}

def fair (κ : ℝ) (i L : ℕ) :=
  {x | t.cost μ i L x ≤ 2 * tariff (κ/4) b * t.errors i L x}

def mark (κ : ℝ) (i L : ℕ) := t.tail μ κ i L ∩ t.fair μ κ i L

omit [IsFiniteMeasure μ] in
theorem tail_meas (κ : ℝ) (i L : ℕ) : MeasurableSet (t.tail μ κ i L) :=
  measurableSet_le measurable_const (surprise_known μ (t.deeper i L)).measurable

omit [IsFiniteMeasure μ] in
theorem fair_meas (κ : ℝ) (i L : ℕ) : MeasurableSet (t.fair μ κ i L) :=
  measurableSet_le (surprise_known μ (t.deeper i L)).measurable
    (measurable_const.mul ((Finset.Ico i (i+L)).measurable_fun_sum
      fun j _ => measurable_const.indicator (t.meas j)))

omit [IsFiniteMeasure μ] in
theorem mark_meas (κ : ℝ) (i L : ℕ) : MeasurableSet (t.mark μ κ i L) :=
  (t.tail_meas μ κ i L).inter (t.fair_meas μ κ i L)

theorem retain {i L : ℕ} {κ : ℝ} (pos : 0 < κ) (hD : D ∈ (t.R i).parts)
    (mB : MeasurableSet B) (sub : B ⊆ D) :
    μ.real (B ∩ t.tail μ κ i L) ≤
      μ.real (B ∩ t.mark μ κ i L) + tolerance (κ/4 * L) * μ.real D := by
  have m := mB.inter (t.tail_meas μ κ i L)
  have cut := cut_mass μ m (t.fair_meas μ κ i L)
  have upper := t.adverse μ (i := i) (L := L) pos hD (m.inter (t.fair_meas μ κ i L).compl)
    (fun _ h => sub h.1.1) (fun _ h => h.1.2)
    (fun x h => le_of_not_ge (show ¬ t.cost μ i L x ≤ 2 * tariff (κ/4) b * t.errors i L x from h.2))
  rw [mark,←inter_assoc,←cut]
  exact add_le_add_right upper _

theorem conditional {i L : ℕ} {κ : ℝ} (pos : 0 < κ) (hD : D ∈ (t.R i).parts)
    (mB : MeasurableSet B) (sub : B ⊆ D) (live : 0 < μ.real B)
    (length : 4 + (bits (μ.real B) - bits (μ.real D)) ≤ κ/4 * L)
    (bad : μ.real B / 8 ≤ μ.real (B ∩ t.tail μ κ i L)) :
    μ.real B / 16 ≤ μ.real (B ∩ t.mark μ κ i L) := by
  have ht : tolerance 4 = 1/16 := by
    norm_cast
    norm_num [tolerance]
  have le : tolerance (κ/4 * L) * μ.real D ≤ μ.real B / 16 := by
    have dp := live.trans_le (measureReal_mono sub)
    have less : tolerance (κ/4 * L) * μ.real D ≤ tolerance 4 * μ.real B := by
      apply (cost_iff (mul_pos (tolerance_pos _) dp) live 4).mp
      rw [Angles.bits_shift _ dp]
      linarith only [length]
    rw [ht] at less
    linarith only [less]
  linarith only [bad,le,t.retain μ (L := L) pos hD mB sub]

end Tree

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! An arbitrary choice of the run length at each marked time and
path. The expected price is bounded by actual prediction errors. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

namespace Tree
variable {Ω : Type*} [MeasurableSpace Ω] {b : ℕ} (t : Tree Ω b)
    (μ : Measure Ω) [IsFiniteMeasure μ] {B D E : Set Ω}
open Components

def prize (κ : ℝ) (H i : ℕ) :=
  {x | ∃ L : ℕ, 0 < L ∧ i + L ≤ H ∧ x ∈ t.mark μ κ i L}

omit [IsFiniteMeasure μ] in
theorem prize_meas (κ : ℝ) (H i : ℕ) : MeasurableSet (t.prize μ κ H i) := by
  unfold prize
  rw [Set.setOf_exists]
  refine MeasurableSet.iUnion fun L => ?_
  by_cases a : 0 < L
  · by_cases d : i + L ≤ H
    · simp only [a,d,true_and,Set.setOf_mem_eq]
      exact t.mark_meas μ κ i L
    · simp [d]
  · simp [a]

omit [IsFiniteMeasure μ] in
theorem collected (κ : ℝ) (d H : ℕ) (x : Ω) (nn : ∀ i, 0 ≤ t.item μ i x) :
    (∑ i ∈ Finset.range d, (t.prize μ κ H i).indicator (t.item μ i) x) ≤
      2 * (2 * tariff (κ/4) b) * ∑ j ∈ Finset.range H, t.miss j x := by
  let s := (Finset.range d).filter fun i => x ∈ t.prize μ κ H i
  have ex : ∀ i ∈ s, ∃ L : ℕ, 0 < L ∧ i + L ≤ H ∧ x ∈ t.mark μ κ i L :=
    fun _ h => (Finset.mem_filter.mp h).2
  choose! L pos stop good using ex
  simp only [Set.indicator,←Finset.sum_filter]
  refine charge L s (Finset.range H) (fun i => t.item μ i x) (fun i => t.miss i x)
    nn (fun i => t.miss_nn i x) (mul_nonneg (by norm_num) (tariff_pos _ _).le) pos ?_ ?_
  · intro i hi j hj
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hj).2.trans_le (stop i hi))
  · intro i hi
    rw [run,total]
    exact (good i hi).2

theorem collected_price (κ : ℝ) (d H : ℕ) :
    (∑ i ∈ Finset.range d, ∫ x in t.prize μ κ H i, t.item μ i x ∂μ) ≤
      2 * (2 * tariff (κ/4) b) * ∑ j ∈ Finset.range H, μ.real (t.E j) := by
  have left (i : ℕ) : Integrable ((t.prize μ κ H i).indicator (t.item μ i)) μ :=
    (surprise_int μ _ _).indicator (t.prize_meas μ κ H i)
  have a := integrable_finset_sum (Finset.range d) fun i _ => left i
  have b' := integrable_finset_sum (Finset.range H) fun j _ => t.miss_int μ j
  have le := integral_mono_ae a (b'.const_mul (2 * (2 * tariff (κ/4) b)))
    (by
      have pos : ∀ᵐ x ∂μ, ∀ i, 0 ≤ t.item μ i x :=
        ae_all_iff.mpr fun i => surprise_ae μ (t.nest i)
      filter_upwards [pos] with x hx using t.collected μ κ d H x hx)
  rw [integral_const_mul,integral_finset_sum _ (fun i _ => left i),
    integral_finset_sum _ (fun i _ => t.miss_int μ i)] at le
  have eq (j : ℕ) : (∫ x, t.miss j x ∂μ) = μ.real (t.E j) := by
    simpa only [setIntegral_univ,univ_inter] using t.miss_total μ j univ
  simpa only [integral_indicator (t.prize_meas μ κ H _),eq] using le

end Tree

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! Causal exponentially weighted errors. A single causal convolution
absorbs arbitrary and history-dependent run lengths, without grouping
by equal lengths or by the sizes of the children. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

open Components

def decay (η : ℝ) (i j : ℕ) := if i ≤ j then tolerance η ^ (j-i) else 0

theorem decay_nn (η : ℝ) (i j : ℕ) : 0 ≤ decay η i j := by
  unfold decay
  split
  · exact pow_nonneg (tolerance_pos η).le _
  · exact le_rfl

theorem decay_total {η : ℝ} (pos : 0 < η) (d j : ℕ) :
    (∑ i ∈ Finset.range d, decay η i j) ≤ (1 - tolerance η)⁻¹ := by
  have lt : tolerance η < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos pos)
  have nn := (tolerance_pos η).le
  simp only [decay,←Finset.sum_filter]
  have sub : (Finset.range d).filter (fun i => i ≤ j) ⊆ Finset.range (j+1) :=
    fun _ h => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp h).2)
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), tolerance η ^ (j-i) :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => pow_nonneg nn _)
    _ = ∑ i ∈ Finset.range (j+1), tolerance η ^ i :=
      Finset.sum_range_reflect (fun i => tolerance η ^ i) (j+1)
    _ ≤ _ := by
      rw [←tsum_geometric_of_lt_one nn lt]
      exact (summable_geometric_of_lt_one nn lt).sum_le_tsum _ (fun _ _ => pow_nonneg nn _)

namespace Tree
variable {Ω : Type*} [MeasurableSpace Ω] {b : ℕ} (t : Tree Ω b)
    (μ : Measure Ω) [IsFiniteMeasure μ] {B D E : Set Ω}

def discounted (η : ℝ) (H i : ℕ) (D : Set Ω) :=
  ∑ j ∈ Finset.range H, decay η i j * μ.real (D ∩ t.E j)

omit [IsFiniteMeasure μ] in
theorem discounted_nn (η : ℝ) (H i : ℕ) (D : Set Ω) :
    0 ≤ t.discounted μ η H i D :=
  Finset.sum_nonneg fun j _ => mul_nonneg (decay_nn η i j) measureReal_nonneg

theorem discount_block {η : ℝ} (pos : 0 < η) {H i L : ℕ} (stop : i + L ≤ H) (D : Set Ω) :
    tolerance (η * L) * (∫ x in D, t.errors i L x ∂μ) ≤ t.discounted μ η H i D := by
  unfold errors
  rw [integral_finset_sum _ (fun j _ => (t.miss_int μ j).integrableOn),Finset.mul_sum,
    discounted]
  have sub : Finset.Ico i (i+L) ⊆ Finset.range H :=
    fun _ h => Finset.mem_range.mpr ((Finset.mem_Ico.mp h).2.trans_le stop)
  refine (Finset.sum_le_sum (s := Finset.Ico i (i+L))
    (g := fun j => decay η i j * μ.real (D ∩ t.E j)) ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg sub
      (fun j _ _ => mul_nonneg (decay_nn η i j) measureReal_nonneg))
  intro j hj
  obtain ⟨a,c⟩ := Finset.mem_Ico.mp hj
  rw [miss_total]
  simp only [decay,if_pos a,←Angles.tolerance_power,mul_comm η]
  exact mul_le_mul_of_nonneg_right (tolerance_anti
    (mul_le_mul_of_nonneg_right (by exact_mod_cast show j - i ≤ L by omega) pos.le))
    measureReal_nonneg

end Tree

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! The conditional tail failure in the moving argument. Vouchers
are nonnegative even on null rows and sum by the actual tree. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

namespace Tree
variable {Ω : Type*} [MeasurableSpace Ω] {b : ℕ} (t : Tree Ω b)
    (μ : Measure Ω) [IsFiniteMeasure μ] {B D E : Set Ω}
open Components

def voucher (κ : ℝ) (H i : ℕ) (D U : Set Ω) :=
  ∫ x in (t.prize μ κ H i ∩ D) ∩ U, t.item μ i x ∂μ

theorem voucher_nn (κ : ℝ) (H i : ℕ) (D U : Set Ω) :
    0 ≤ t.voucher μ κ H i D U :=
  integral_nonneg_of_ae (ae_restrict_of_ae (surprise_ae μ (t.nest i)))

theorem voucher_row (κ : ℝ) (H i : ℕ) :
    rowFee (t.R i) (t.R (i+1)) (t.voucher μ κ H i) =
      ∫ x in t.prize μ κ H i, t.item μ i x ∂μ := by
  have ok : Integrable (t.item μ i) μ := surprise_int μ _ _
  have m := t.prize_meas μ κ H i
  rw [rowFee,(t.R i).integral_sum μ m ok]
  exact Finset.sum_congr rfl fun D hd =>
    ((t.R (i+1)).integral_sum μ (m.inter ((t.R i).part_meas hd)) ok).symm

theorem voucher_total (κ : ℝ) (H d : ℕ) :
    (∑ i ∈ Finset.range d, rowFee (t.R i) (t.R (i+1)) (t.voucher μ κ H i)) ≤
      2 * (2 * tariff (κ/4) b) * ∑ j ∈ Finset.range H, μ.real (t.E j) := by
  simp_rw [voucher_row]
  exact t.collected_price μ κ d H

theorem conditional_bill {i L H : ℕ} {κ : ℝ} (pos : 0 < κ)
    (hd : D ∈ (t.R i).parts) {U : Set Ω} (hu : U ∈ (t.R (i+1)).parts)
    (live : 0 < μ.real (D ∩ U)) (start : 0 < L) (stop : i + L ≤ H)
    (length : 4 + (bits (μ.real (D ∩ U)) - bits (μ.real D)) ≤ κ/4 * L)
    (bad : μ.real (D ∩ U) / 8 ≤ μ.real ((D ∩ U) ∩ t.tail μ κ i L)) :
    edgeCost μ D (D ∩ U) ≤ 16 * t.voucher μ κ H i D U := by
  have mC := ((t.R i).part_meas hd).inter ((t.R (i+1)).part_meas hu)
  have keep := t.conditional μ pos hd mC inter_subset_left live length bad
  have lower : μ.real (D ∩ U) / 16 ≤ μ.real ((t.prize μ κ H i ∩ D) ∩ U) :=
    keep.trans (measureReal_mono fun x hx => ⟨⟨⟨L,start,stop,hx.2⟩,hx.1.1⟩,hx.1.2⟩)
  have sub : U ⊆ D := by
    obtain ⟨x,hx⟩ : (D ∩ U).Nonempty := by
      by_contra! e
      rw [e,measureReal_empty] at live
      exact (lt_irrefl _ live)
    rw [←(t.R i).eq_of_mem hd hx.1,←(t.R (i+1)).eq_of_mem hu hx.2]
    exact t.nest i x
  have eq : EqOn (t.item μ i) (fun _ => bits (μ.real (D ∩ U)) - bits (μ.real D))
      ((t.prize μ κ H i ∩ D) ∩ U) := by
    intro x hx
    rw [item,surprise,(t.R i).eq_of_mem hd hx.1.2,(t.R (i+1)).eq_of_mem hu hx.2,
      inter_eq_right.mpr sub]
  have nn := sub_nonneg.mpr (Angles.bits_mono live (measureReal_mono inter_subset_left))
  rw [edgeCost,voucher,setIntegral_congr_fun
    (((t.prize_meas μ κ H i).inter ((t.R i).part_meas hd)).inter
      ((t.R (i+1)).part_meas hu)) eq,setIntegral_const,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right lower nn]

end Tree

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! The failure of the tail bound on the whole parent pays for an
arbitrary child in that parent from discounted prediction errors. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

namespace Tree
variable {Ω : Type*} [MeasurableSpace Ω] {b : ℕ} (t : Tree Ω b)
    (μ : Measure Ω) [IsFiniteMeasure μ] {B D E : Set Ω}
open Components

theorem alltail_load {i L : ℕ} {κ η : ℝ} (pos : 0 < κ)
    (hd : D ∈ (t.R i).parts) (length : 1 + η * L ≤ κ/4 * L)
    (bad : tolerance (η * L) * μ.real D ≤ μ.real (D ∩ t.tail μ κ i L)) :
    tolerance (η * L) * μ.real D * (κ * L) ≤
      4 * tariff (κ/4) b * (∫ x in D, t.errors i L x ∂μ) := by
  have mD := (t.R i).part_meas hd
  have retained := t.retain μ (L := L) pos hd mD Subset.rfl
  have cut := mul_le_mul_of_nonneg_right (tolerance_anti length)
    (measureReal_nonneg (μ := μ) (s := D))
  rw [Grid.tolerance_add,show tolerance 1 = 1/2 by norm_num [tolerance]] at cut
  let B := D ∩ t.mark μ κ i L
  have mB : MeasurableSet B := mD.inter (t.mark_meas μ κ i L)
  have mass : tolerance (η * L) * μ.real D ≤ 2 * μ.real B := by
    unfold B
    linarith only [cut,bad,retained]
  have lower : μ.real B * (κ * L) ≤
      2 * tariff (κ/4) b * (∫ x in B, t.errors i L x ∂μ) := by
    have le : (∫ _ in B, κ * L ∂μ) ≤ ∫ x in B, 2 * tariff (κ/4) b * t.errors i L x ∂μ := by
      refine integral_mono_ae (integrable_const _) ((t.errors_int μ i L).integrableOn.const_mul _) ?_
      filter_upwards [ae_restrict_mem mB] with x hx
      exact le_trans (show κ * L ≤ t.cost μ i L x from hx.2.1) hx.2.2
    rwa [setIntegral_const,smul_eq_mul,integral_const_mul] at le
  have monotone : (∫ x in B, t.errors i L x ∂μ) ≤ ∫ x in D, t.errors i L x ∂μ := by
    exact setIntegral_mono_set (t.errors_int μ i L).integrableOn
      (Filter.Eventually.of_forall fun x => Finset.sum_nonneg fun j _ => t.miss_nn j x)
      (Filter.Eventually.of_forall fun _ h => h.1)
  linarith only [mul_le_mul_of_nonneg_right mass (mul_nonneg pos.le (Nat.cast_nonneg L)),lower,
    mul_le_mul_of_nonneg_left monotone (tariff_pos (κ/4) b).le]

theorem alltail_bill {i L H : ℕ} {κ η : ℝ} (pos : 0 < κ) (he : 0 < η)
    (hd : D ∈ (t.R i).parts) (sub : B ⊆ D) (live : 0 < μ.real B)
    (long : 1 + η * L ≤ κ/4 * L) (stop : i + L ≤ H)
    (small : 2 * (η * L) ≤ 1 + (bits (μ.real B) - bits (μ.real D)))
    (cap : bits (μ.real B) - bits (μ.real D) ≤ L)
    (bad : tolerance (η * L) * μ.real D ≤ μ.real (D ∩ t.tail μ κ i L)) :
    edgeCost μ D B ≤ 8 * tariff (κ/4) b / κ * t.discounted μ η H i D := by
  have load := t.alltail_load μ pos hd long bad
  have discount := t.discount_block μ he stop D
  have cost := mul_le_mul_of_nonneg_left cap live.le
  have mass : μ.real B ≤ 2 * tolerance (η * L) * (tolerance (η * L) * μ.real D) := by
    have p := mul_pos (tolerance_pos 1) live
    have dp := live.trans_le (measureReal_mono sub)
    have le : tolerance 1 * μ.real B ≤ tolerance (2 * (η * L)) * μ.real D := by
      apply (cost_iff p dp _).mp
      rw [Angles.bits_shift _ live]
      linarith only [small]
    rw [show tolerance 1 = 1/2 by norm_num [tolerance],two_mul,Grid.tolerance_add] at le
    linarith only [le]
  have bill := mul_le_mul_of_nonneg_left load (tolerance_pos (η * L)).le
  rw [edgeCost,div_mul_eq_mul_div,le_div_iff₀ pos]
  linarith only [mul_le_mul_of_nonneg_right cost pos.le,
    mul_le_mul_of_nonneg_right mass (mul_nonneg pos.le (Nat.cast_nonneg L)),bill,
    mul_le_mul_of_nonneg_left discount (tariff_pos (κ/4) b).le]

end Tree

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! Simultaneous costs for both tail failures at arbitrary moving
children, paid for by a single sum of error probabilities. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

namespace Tree
variable {Ω : Type*} [MeasurableSpace Ω] {b : ℕ} (t : Tree Ω b)
    (μ : Measure Ω) [IsFiniteMeasure μ] {B D E : Set Ω}
open Components

theorem discounted_sum (η : ℝ) (H i : ℕ) :
    (∑ D ∈ (t.R i).parts, t.discounted μ η H i D) =
      ∑ j ∈ Finset.range H, decay η i j * μ.real (t.E j) := by
  unfold discounted
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [←Finset.mul_sum]
  exact congrArg (decay η i j * ·)
    (by simpa only [inter_comm] using (t.R i).mass_sum μ (t.meas j))

theorem weighted_total {η : ℝ} (pos : 0 < η) (H d : ℕ) :
    (∑ i ∈ Finset.range d, rowFee (t.R i) (t.R (i+1)) (carry (t.discounted μ η H i))) ≤
      b * (1 - tolerance η)⁻¹ * ∑ j ∈ Finset.range H, μ.real (t.E j) := by
  refine (Finset.sum_le_sum (s := Finset.range d)
    (fun i _ => carry_total (t.list i) (t.discounted_nn μ η H i))).trans ?_
  rw [←Finset.mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simp_rw [discounted_sum]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (decay_total pos d j) measureReal_nonneg

def allowance (κ η : ℝ) (H i : ℕ) (D U : Set Ω) :=
  16 * t.voucher μ κ H i D U +
    8 * tariff (κ/4) b / κ * carry (t.discounted μ η H i) D U

def coefficient (κ η : ℝ) (b : ℕ) :=
  16 * (2 * (2 * tariff (κ/4) b)) +
    8 * tariff (κ/4) b / κ * (b * (1 - tolerance η)⁻¹)

theorem allowance_nn {κ : ℝ} (pos : 0 < κ) (η : ℝ) (H i : ℕ) (D U : Set Ω) :
    0 ≤ t.allowance μ κ η H i D U :=
  add_nonneg (mul_nonneg (by norm_num) (t.voucher_nn μ κ H i D U))
    (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (tariff_pos _ _).le) pos.le)
      (carry_nonneg (t.discounted_nn μ η H i) D U))

theorem allowance_total {κ η : ℝ} (pos : 0 < κ) (he : 0 < η) (H d : ℕ) :
    (∑ i ∈ Finset.range d, rowFee (t.R i) (t.R (i+1)) (t.allowance μ κ η H i)) ≤
      coefficient κ η b * ∑ j ∈ Finset.range H, μ.real (t.E j) := by
  have ok : 0 ≤ 8 * tariff (κ/4) b / κ :=
    div_nonneg (mul_nonneg (by norm_num) (tariff_pos _ _).le) pos.le
  have a := add_le_add (mul_le_mul_of_nonneg_left (t.voucher_total μ κ H d)
    (by norm_num : (0:ℝ) ≤ 16)) (mul_le_mul_of_nonneg_left (t.weighted_total μ he H d) ok)
  rw [coefficient,add_mul,mul_assoc,mul_assoc (8 * tariff (κ/4) b / κ)]
  simpa only [rowFee,allowance,Finset.sum_add_distrib,←Finset.mul_sum] using a

end Tree

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! Simultaneous screening at the actual ceiling of the child's
surprise. For tested edges the two tail thresholds now hold outright. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

namespace Tree
variable {Ω : Type*} [MeasurableSpace Ω] {b : ℕ} (t : Tree Ω b)
    (μ : Measure Ω) [IsFiniteMeasure μ] {B D E : Set Ω}
open Components

def passes (κ η : ℝ) (i L : ℕ) (D C : Set Ω) :=
  μ.real (C ∩ t.tail μ κ i L) ≤ μ.real C / 8 ∧
    μ.real (D ∩ t.tail μ κ i L) ≤ tolerance (η * L) * μ.real D

theorem screen {κ η : ℝ} (pos : 0 < κ) (he : 0 < η) {H i L : ℕ}
    (hd : D ∈ (t.R i).parts) {U : Set Ω} (hu : U ∈ (t.R (i+1)).parts)
    (live : 0 < μ.real (D ∩ U)) (start : 0 < L) (stop : i + L ≤ H)
    (length : 4 + (bits (μ.real (D ∩ U)) - bits (μ.real D)) ≤ κ/4 * L)
    (long : 1 + η * L ≤ κ/4 * L)
    (small : 2 * (η * L) ≤ 1 + (bits (μ.real (D ∩ U)) - bits (μ.real D)))
    (cap : bits (μ.real (D ∩ U)) - bits (μ.real D) ≤ L) :
    t.passes μ κ η i L D (D ∩ U) ∨ edgeCost μ D (D ∩ U) ≤ t.allowance μ κ η H i D U := by
  unfold passes
  by_cases a : μ.real ((D ∩ U) ∩ t.tail μ κ i L) ≤ μ.real (D ∩ U) / 8
  · by_cases c : μ.real (D ∩ t.tail μ κ i L) ≤ tolerance (η * L) * μ.real D
    · exact Or.inl ⟨a,c⟩
    right
    rw [allowance,carry_eq μ live]
    exact (t.alltail_bill μ pos he hd inter_subset_left live long stop small cap
      (le_of_not_ge c)).trans (le_add_of_nonneg_left (mul_nonneg (by norm_num)
        (t.voucher_nn μ κ H i D U)))
  right
  exact (t.conditional_bill μ pos hd hu live start stop length (le_of_not_ge a)).trans
    (le_add_of_nonneg_right (mul_nonneg
      (div_nonneg (mul_nonneg (by norm_num) (tariff_pos _ _).le) pos.le)
      (carry_nonneg (t.discounted_nn μ η H i) D U)))

def slow (M : ℕ) : ℝ := 1 / (2 * M)

theorem slow_pos {M : ℕ} (hm : 0 < M) : 0 < slow M := by unfold slow; positivity

theorem slow_mul {M : ℕ} (hm : 0 < M) (u : ℕ) :
    slow M * (M * u : ℕ) = u / 2 := by
  rw [slow,Nat.cast_mul]
  have h : 0 < (M:ℝ) := by exact_mod_cast hm
  field_simp

theorem ceiling_screen {κ : ℝ} (pos : 0 < κ) {M : ℕ} (hm : 0 < M) (many : 16 ≤ κ * M)
    {H i : ℕ} (hd : D ∈ (t.R i).parts) {U : Set Ω} (hu : U ∈ (t.R (i+1)).parts)
    (live : 0 < μ.real (D ∩ U)) (high : 2 ≤ bits (μ.real (D ∩ U)) - bits (μ.real D))
    (stop : i + M * ⌈bits (μ.real (D ∩ U)) - bits (μ.real D)⌉₊ ≤ H) :
    t.passes μ κ (slow M) i (M * ⌈bits (μ.real (D ∩ U)) - bits (μ.real D)⌉₊) D (D ∩ U) ∨
      edgeCost μ D (D ∩ U) ≤ t.allowance μ κ (slow M) H i D U := by
  let J := bits (μ.real (D ∩ U)) - bits (μ.real D)
  let u := ⌈J⌉₊
  have hJ : 2 ≤ J := high
  have lo : J ≤ u := Nat.le_ceil _
  have hi : (u:ℝ) < J + 1 := Nat.ceil_lt_add_one (by linarith only [hJ])
  have two := hJ.trans lo
  have hp : 0 < u := by exact_mod_cast (show (0:ℝ) < u by linarith only [two])
  have hL : (u:ℝ) ≤ (M * u : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_left u hm
  have big : 4 * (u:ℝ) ≤ κ/4 * (M * u : ℕ) := by
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right many (Nat.cast_nonneg u : (0:ℝ) ≤ u)]
  refine t.screen μ pos (slow_pos hm) hd hu live (Nat.mul_pos hm hp) stop ?_ ?_ ?_ (lo.trans hL)
  · change 4 + J ≤ κ/4 * (M * u : ℕ)
    linarith only [big,two,lo]
  · rw [slow_mul hm]
    change 1 + (u:ℝ)/2 ≤ κ/4 * (M * u : ℕ)
    linarith only [big,two]
  · rw [slow_mul hm]
    change 2 * ((u:ℝ)/2) ≤ 1 + J
    linarith only [hi]

end Tree

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! End ranges of surprise. Gibbs' inequality with the prediction
one charges a preferred child, and a fixed light prediction handles
all children beyond a logarithmic cutoff. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

namespace Tree
variable {Ω : Type*} [MeasurableSpace Ω] {b : ℕ} (t : Tree Ω b)
    (μ : Measure Ω) [IsFiniteMeasure μ] {B D E : Set Ω}
open Components

theorem main_cost {i : ℕ} (hd : D ∈ (t.R i).parts) {U : Set Ω}
    (hu : U ∈ (t.R (i+1)).parts) (main : t.guess i D = U) :
    edgeCost μ D (D ∩ U) ≤ (Real.log 2)⁻¹ * μ.real (D ∩ t.E i) := by
  have sub : D ∩ Uᶜ ⊆ D ∩ t.E i := by
    intro x hx
    refine ⟨hx.1,?_⟩
    by_contra a
    have h := t.correct i x a
    rw [(t.R i).eq_of_mem hd hx.1,main] at h
    exact hx.2 (h ▸ (t.R (i+1)).mem x)
  have price := gibbs_atom (w := μ.real (D ∩ U)) (a := μ.real D) measureReal_nonneg
    (measureReal_mono inter_subset_left) (q := 1) zero_le_one (fun _ => one_pos)
  rw [show bits 1 = 0 by simp [bits],mul_zero,zero_add,mul_one] at price
  have cut := cut_mass μ ((t.R i).part_meas hd) ((t.R (i+1)).part_meas hu)
  rw [inv_mul_eq_div]
  exact price.trans (div_le_div_of_nonneg_right (by
    linarith only [cut,measureReal_mono (μ := μ) sub]) log_two_pos.le)

theorem cheap_cost {i : ℕ} (hd : D ∈ (t.R i).parts) {U : Set Ω}
    (hu : U ∈ (t.R (i+1)).parts) {r : ℝ} (hr : 0 ≤ r)
    (easy : t.guess i D = U ∨ bits (μ.real (D ∩ U)) - bits (μ.real D) ≤ r) :
    edgeCost μ D (D ∩ U) ≤ ((Real.log 2)⁻¹ + r) * μ.real (D ∩ t.E i) := by
  rw [add_mul]
  by_cases main : t.guess i D = U
  · exact (t.main_cost μ hd hu main).trans (le_add_of_nonneg_right (mul_nonneg hr
      measureReal_nonneg))
  have sub : D ∩ U ⊆ D ∩ t.E i := by
    intro x hx
    refine ⟨hx.1,?_⟩
    by_contra a
    have h := t.correct i x a
    rw [(t.R i).eq_of_mem hd hx.1,(t.R (i+1)).eq_of_mem hu hx.2] at h
    exact main h.symm
  rw [edgeCost,mul_comm (μ.real (D ∩ U))]
  exact (mul_le_mul (easy.resolve_left main) (measureReal_mono sub) measureReal_nonneg hr).trans
    (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr log_two_pos.le) measureReal_nonneg))

theorem remote_cost (sub : B ⊆ D) {r : ℝ} (dear : r ≤ bits (μ.real B) - bits (μ.real D)) :
    edgeCost μ D B ≤ 2 / Real.log 2 * tolerance (r/2) * μ.real D := by
  have price := gibbs_atom (w := μ.real B) (a := μ.real D) measureReal_nonneg
    (measureReal_mono sub) (q := tolerance (r/2)) (tolerance_pos _).le (fun _ => tolerance_pos _)
  rw [Angles.bits_tolerance] at price
  have tail := div_le_div_of_nonneg_right (sub_le_self (μ.real D * tolerance (r/2))
    (measureReal_nonneg (μ := μ) (s := B))) log_two_pos.le
  rw [edgeCost,show 2 / Real.log 2 * tolerance (r/2) * μ.real D =
    2 * (μ.real D * tolerance (r/2) / Real.log 2) by ring]
  linarith only [price,tail,mul_le_mul_of_nonneg_left dear
    (measureReal_nonneg (μ := μ) (s := B))]

end Tree

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! Aggregate costs for the two tail failures and the endpoint
ranges. The bound has no logarithmic loss in the number of levels. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

namespace Tree
variable {Ω : Type*} [MeasurableSpace Ω] {b : ℕ} (t : Tree Ω b)
    (μ : Measure Ω) [IsFiniteMeasure μ] {B D E : Set Ω}
open Components

def ends (r R : ℝ) (i : ℕ) (D : Set Ω) :=
  ((Real.log 2)⁻¹ + r) * μ.real (D ∩ t.E i) +
    2 / Real.log 2 * tolerance (R/2) * μ.real D

def bill (κ η r R : ℝ) (H i : ℕ) (D U : Set Ω) :=
  t.allowance μ κ η H i D U + carry (t.ends μ r R i) D U

theorem cheap_pos {r : ℝ} (hr : 0 ≤ r) : 0 ≤ (Real.log 2)⁻¹ + r :=
  add_nonneg (inv_nonneg.mpr log_two_pos.le) hr

theorem remote_pos (R : ℝ) : 0 ≤ 2 / Real.log 2 * tolerance (R/2) :=
  mul_nonneg (div_nonneg (by norm_num) log_two_pos.le) (tolerance_pos _).le

omit [IsFiniteMeasure μ] in
theorem ends_nn {r : ℝ} (hr : 0 ≤ r) (R : ℝ) (i : ℕ) (D : Set Ω) :
    0 ≤ t.ends μ r R i D :=
  add_nonneg (mul_nonneg (cheap_pos hr) measureReal_nonneg)
    (mul_nonneg (remote_pos R) measureReal_nonneg)

theorem bill_nn {κ r : ℝ} (pos : 0 < κ) (hr : 0 ≤ r)
    (η R : ℝ) (H i : ℕ) (D U : Set Ω) : 0 ≤ t.bill μ κ η r R H i D U :=
  add_nonneg (t.allowance_nn μ pos η H i D U)
    (carry_nonneg (t.ends_nn μ hr R i) D U)

theorem ends_row {r : ℝ} (hr : 0 ≤ r) (R : ℝ) (i : ℕ) :
    rowFee (t.R i) (t.R (i+1)) (carry (t.ends μ r R i)) ≤
      b * (((Real.log 2)⁻¹ + r) * μ.real (t.E i) +
        2 / Real.log 2 * tolerance (R/2) * μ.real univ) := by
  refine (carry_total (t.list i) (t.ends_nn μ hr R i)).trans_eq ?_
  have a : (∑ D ∈ (t.R i).parts, μ.real (D ∩ t.E i)) = μ.real (t.E i) := by
    simpa only [inter_comm] using (t.R i).mass_sum μ (t.meas i)
  have c : (∑ D ∈ (t.R i).parts, μ.real D) = μ.real univ := by
    simpa only [univ_inter] using (t.R i).mass_sum μ MeasurableSet.univ
  unfold ends
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,a,c]

theorem bill_total {κ η r : ℝ} (pos : 0 < κ) (he : 0 < η) (hr : 0 ≤ r)
    (R : ℝ) {H : ℕ} {I : Finset ℕ} (le : I ⊆ Finset.range H) :
    (∑ i ∈ I, rowFee (t.R i) (t.R (i+1)) (t.bill μ κ η r R H i)) ≤
      (coefficient κ η b + b * ((Real.log 2)⁻¹ + r)) *
        (∑ j ∈ Finset.range H, μ.real (t.E j)) +
      b * (2 / Real.log 2) * ((I.card:ℝ) * tolerance (R/2)) * μ.real univ := by
  have endsBound := Finset.sum_le_sum (s := I) (fun i _ => t.ends_row μ hr R i)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul] at endsBound
  have more : (∑ j ∈ I, μ.real (t.E j)) ≤ ∑ j ∈ Finset.range H, μ.real (t.E j) :=
    Finset.sum_le_sum_of_subset_of_nonneg le (fun _ _ _ => measureReal_nonneg)
  have split (i : ℕ) : rowFee (t.R i) (t.R (i+1)) (t.bill μ κ η r R H i) =
      rowFee (t.R i) (t.R (i+1)) (t.allowance μ κ η H i) +
      rowFee (t.R i) (t.R (i+1)) (carry (t.ends μ r R i)) := by
    simp only [rowFee,bill,Finset.sum_add_distrib]
  simp_rw [split,Finset.sum_add_distrib]
  have al : (∑ i ∈ I, rowFee (t.R i) (t.R (i+1)) (t.allowance μ κ η H i)) ≤
      ∑ i ∈ Finset.range H, rowFee (t.R i) (t.R (i+1)) (t.allowance μ κ η H i) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg le fun i _ _ => ?_
    exact Finset.sum_nonneg fun D _ => Finset.sum_nonneg fun U _ =>
      t.allowance_nn μ pos η H i D U
  refine (add_le_add (al.trans (t.allowance_total μ pos he H H)) endsBound).trans ?_
  have paid := mul_le_mul_of_nonneg_left more
    (mul_nonneg (Nat.cast_nonneg b) (cheap_pos hr))
  linarith only [paid]

end Tree

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! At every parent, screen both tails on the prescribed discrete
range. Only nonpreferred children of intermediate surprise remain. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

namespace Tree
variable {Ω : Type*} [MeasurableSpace Ω] {b : ℕ} (t : Tree Ω b)
    (μ : Measure Ω) [IsFiniteMeasure μ] {B D E : Set Ω}
open Components

def units (D C : Set Ω) := ⌈bits (μ.real C) - bits (μ.real D)⌉₊

structure Candidate (κ : ℝ) (M : ℕ) (r R : ℝ) (i : ℕ) (D U : Set Ω) : Prop where
  live : 0 < μ.real (D ∩ U)
  separate : t.guess i D ≠ U
  lower : r < bits (μ.real (D ∩ U)) - bits (μ.real D)
  upper : bits (μ.real (D ∩ U)) - bits (μ.real D) < R
  tails : t.passes μ κ (slow M) i (M * units μ D (D ∩ U)) D (D ∩ U)

theorem candidate_or_paid {κ r R : ℝ} (pos : 0 < κ) {M : ℕ} (hm : 0 < M)
    (many : 16 ≤ κ * M) (hr : 2 ≤ r) {H i : ℕ} (stop : i + M * ⌈R⌉₊ ≤ H)
    (hd : D ∈ (t.R i).parts) {U : Set Ω} (hu : U ∈ (t.R (i+1)).parts) :
    t.Candidate μ κ M r R i D U ∨ edgeCost μ D (D ∩ U) ≤ t.bill μ κ (slow M) r R H i D U := by
  have nn : 0 ≤ r := le_trans (by norm_num) hr
  rcases (measureReal_nonneg (μ := μ) (s := D ∩ U)).eq_or_lt with z|live
  · right
    rw [edgeCost,←z,zero_mul]
    exact t.bill_nn μ pos nn (slow M) R H i D U
  rw [bill,carry_eq μ live]
  have aux : 0 ≤ t.allowance μ κ (slow M) H i D U := t.allowance_nn μ pos _ _ _ _ _
  by_cases easy : t.guess i D = U ∨ bits (μ.real (D ∩ U)) - bits (μ.real D) ≤ r
  · right
    exact (t.cheap_cost μ hd hu nn easy).trans ((le_add_of_nonneg_right
      (mul_nonneg (remote_pos R) measureReal_nonneg)).trans (le_add_of_nonneg_left aux))
  push Not at easy
  rcases lt_or_ge (bits (μ.real (D ∩ U)) - bits (μ.real D)) R with upper|remote
  · have room := (Nat.add_le_add_left (Nat.mul_le_mul_left M (Nat.ceil_mono upper.le)) i).trans stop
    rcases t.ceiling_screen μ pos hm many hd hu live (hr.trans easy.2.le) room with done|paid
    · exact Or.inl ⟨live,easy.1,easy.2,upper,done⟩
    exact Or.inr (paid.trans (le_add_of_nonneg_right (t.ends_nn μ nn R i D)))
  right
  exact (remote_cost μ inter_subset_left remote).trans ((le_add_of_nonneg_left
    (mul_nonneg (cheap_pos nn) measureReal_nonneg)).trans (le_add_of_nonneg_left aux))

end Tree

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! After both tail screens and the endpoint ranges, a single
observable test or a separate geometric charge suffices on each
remaining child. The combined bound is per tree, without any loss
from the number of possible run lengths. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

namespace Tree
variable {Ω : Type*} [MeasurableSpace Ω] {b : ℕ} (t : Tree Ω b)
    (μ : Measure Ω) [IsFiniteMeasure μ] {B D E : Set Ω}
open Components

def totalFee (κ : ℝ) (M : ℕ) (r R γ : ℝ) (H i : ℕ) (extra : Set Ω → Set Ω → ℝ) :=
  γ * (rowFee (t.R i) (t.R (i+1)) (t.bill μ κ (slow M) r R H i) +
    rowFee (t.R i) (t.R (i+1)) extra)

theorem candidate_layer {κ r R : ℝ} (pos : 0 < κ) {M : ℕ} (hm : 0 < M)
    (many : 16 ≤ κ * M) (hr : 2 ≤ r) {H i : ℕ} (stop : i + M * ⌈R⌉₊ ≤ H)
    (O : Cells Ω) {α ρ : ℝ} (ha : 0 ≤ α) (hp : 0 ≤ ρ) (extra : Set Ω → Set Ω → ℝ)
    (nn : ∀ D ∈ (t.R i).parts, ∀ U ∈ (t.R (i+1)).parts, 0 ≤ extra D U)
    (test : ∀ D ∈ (t.R i).parts, ∀ U ∈ (t.R (i+1)).parts, t.Candidate μ κ M r R i D U →
      Tested μ O α ρ D (D ∩ U) ∨ edgeCost μ D (D ∩ U) ≤ extra D U) :
    (α * ρ / 2) * entropy μ univ (t.R (i+1)) (t.R i) ≤
      cmi μ (t.R (i+1)) O (t.R i) + t.totalFee μ κ M r R (α * ρ / 2) H i extra := by
  let f := t.bill μ κ (slow M) r R H i
  have γ : 0 ≤ α * ρ / 2 := by positivity
  have eq : t.totalFee μ κ M r R (α * ρ / 2) H i extra =
      rowFee (t.R i) (t.R (i+1)) (fun D U => α * ρ / 2 * (f D U + extra D U)) := by
    simp only [totalFee,f,rowFee,←Finset.mul_sum,Finset.sum_add_distrib]
  rw [eq]
  apply tested_layer μ _ _ _ ha
  intro D hd U hu
  have a := nn D hd U hu
  have c : 0 ≤ f D U := t.bill_nn μ pos (le_trans (by norm_num) hr) _ _ _ _ _ _
  rcases t.candidate_or_paid μ pos hm many hr stop hd hu with good|paid
  · rcases test D hd U hu good with yes|other
    · exact Or.inl ⟨yes,mul_nonneg γ (add_nonneg c a)⟩
    exact Or.inr (mul_le_mul_of_nonneg_left (other.trans (le_add_of_nonneg_left c)) γ)
  exact Or.inr (mul_le_mul_of_nonneg_left (paid.trans (le_add_of_nonneg_right a)) γ)

theorem total_bound {κ r : ℝ} (pos : 0 < κ) {M : ℕ} (hm : 0 < M)
    (hr : 2 ≤ r) {H : ℕ} {I : Finset ℕ} (le : I ⊆ Finset.range H) {γ : ℝ} (gain : 0 ≤ γ)
    (R : ℝ) (extra : ℕ → Set Ω → Set Ω → ℝ) :
    (∑ i ∈ I, t.totalFee μ κ M r R γ H i (extra i)) ≤
      γ * ((coefficient κ (slow M) b + b * ((Real.log 2)⁻¹ + r)) *
        (∑ j ∈ Finset.range H, μ.real (t.E j)) +
        b * (2 / Real.log 2) * ((I.card:ℝ) * tolerance (R/2)) * μ.real univ +
        ∑ i ∈ I, rowFee (t.R i) (t.R (i+1)) (extra i)) := by
  unfold totalFee
  rw [←Finset.mul_sum,Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (t.bill_total μ pos (slow_pos hm) (le_trans (by norm_num) hr) R le) _) gain

end Tree

end Rare
end CutOverlaps.Dictionary.MetricCode
end
