import CutOverlaps.ConformalGridTests
import CutOverlaps.GroupGainPrefixTotal
import CutOverlaps.PairBudgetTree
import CutOverlaps.StepChild
import CutOverlaps.StepFrequency

/-! The frequency estimate of StepFrequency and StepCrossings with a general prefix-dependent scale. Only the bounded logarithmic drop is used. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory MobiusOverlaps.Cuts
namespace Pulse
open Continuations Phase Step

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {β κ η : ℝ} {a m D : ℕ} {p : Process A} {U : Finset ℕ} {s : Path A → ℕ → ℝ}

def weight (p : Process A) (a : ℕ) (κ : ℝ) (s : Path A → ℕ → ℝ)
    (β : ℝ) (U : Finset ℕ) (j : ℕ) (w : Path A) : ℝ :=
  if p.good a κ (block 0 (j+1) w) then ((levels (s w) β j U).card : ℝ)
  else 0

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem weight_seen (seen : ∀ i, Depends i (fun w => s w i)) (j : ℕ) :
    Depends (j+1) (weight p a κ s β U j) := by
  intro w v e
  have eq : levels (s w) β j U = levels (s v) β j U := by
    refine Finset.filter_congr ?_
    intro u _
    have one := (seen j).longer (Nat.le_succ j) e
    have two := seen (j+1) e
    change s w j = s v j at one
    change s w (j+1) = s v (j+1) at two
    simp only [Cross,one,two]
  simp only [weight,e,eq]

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem weight_bounds (slow : ∀ w : Path A, Drop (s w) D)
    (pos : 0 ≤ β) (j : ℕ) (w : Path A) :
    0 ≤ weight p a κ s β U j w ∧ weight p a κ s β U j w ≤ D := by
  unfold weight
  split
  · exact ⟨by positivity,Nat.cast_le.mpr (multiplicity (slow w) pos j U)⟩
  exact ⟨le_rfl,by positivity⟩

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem weight_pos {j : ℕ} {w : Path A} (h : 0 < weight p a κ s β U j w) :
    p.good a κ (block 0 (j+1) w) ∧ ∃ u ∈ U, Cross (s w) β j u := by
  unfold weight at h
  split at h
  next good =>
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (Nat.cast_pos.mp h)
    exact ⟨good,u,Finset.mem_filter.mp hu⟩
  exact (lt_irrefl _ h).elim

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem cover_cost (slow : ∀ w : Path A, Drop (s w) D) (pos : 0 ≤ β)
    (start : ∀ w : Path A, ∀ u ∈ U, β * period u < s w 0)
    (finish : ∀ w : Path A, ∀ u ∈ U, s w m ≤ β * period u) (w : Path A) :
    (U.card : ℝ) ≤ (∑ j ∈ Finset.range m, weight p a κ s β U j w) +
      D * ∑ j ∈ Finset.range m, bit (rejected p a κ j) w := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine (crossings U (start w) (finish w)).trans (Finset.sum_le_sum fun j _ => ?_)
  unfold weight
  split
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (bit_nonneg _ _))
  next bad =>
    have mem : w ∈ rejected p a κ j := bad
    rw [bit,indicator_of_mem mem,Pi.one_apply,mul_one,zero_add]
    exact Nat.cast_le.mpr (multiplicity (slow w) pos j U)

theorem frequency (seen : ∀ i, Depends i (fun w => s w i)) (slow : ∀ w : Path A, Drop (s w) D) (pos : 0 ≤ β)
    (start : ∀ w : Path A, ∀ u ∈ U, β * period u < s w 0)
    (finish : ∀ w : Path A, ∀ u ∈ U, s w m ≤ β * period u)
    (tail : ∀ n, p.law.real (prefixEvent (b := n) (fun v => ¬ p.good a κ v)) ≤ η) :
    U.card - D*(m*η) ≤
      ∫ w, ∑ j ∈ Finset.range m, weight p a κ s β U j w ∂p.law := by
  have err (j : ℕ) (_ : j ∈ Finset.range m) :=
    bit_integrable p.law (rejected_meas p a κ j)
  have it (j : ℕ) (_ : j ∈ Finset.range m) :
      Integrable (weight p a κ s β U j) p.law :=
    (weight_seen seen j).integrable p.law
  have h := integral_mono (μ := p.law) (integrable_const (U.card:ℝ))
    ((integrable_finset_sum _ it).add ((integrable_finset_sum _ err).const_mul (D:ℝ)))
    (cover_cost (p := p) (a := a) (κ := κ) slow pos start finish)
  simp only [Pi.add_apply] at h
  rw [integral_const,probReal_univ,one_smul,integral_add (integrable_finset_sum _ it)
      ((integrable_finset_sum _ err).const_mul _),integral_const_mul,
      integral_finset_sum _ err] at h
  refine sub_le_iff_le_add.mpr (h.trans (add_le_add le_rfl ?_))
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hsum := Finset.sum_le_sum (s := Finset.range m)
    (fun j _ => (bit_mean p.law (rejected_meas p a κ j)).trans_le (tail (j+1)))
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hsum

end Pulse

end CutOverlaps.Lorentz
end

/-! Extension of GroupGain.Prefix.paid_row to an arbitrary finite observation. Its proof uses the same prefix weights; it also permits a selector for each detected level. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts
open CutOverlaps.Step CutOverlaps.GroupGain.Prefix
namespace Pulse
open Cells
variable {Y : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    [MeasurableSpace Y] (p : Process A) (μ : Measure Y) [IsProbabilityMeasure μ]
    (O : Cells (Y × Path A))

def invoice (i : ℕ) := Cells.entropy (μ.prod p.law) univ O (R A Y i)

theorem invoice_anti : Antitone (invoice p μ O) :=
  fun _ _ h => entropy_mono _ MeasurableSet.univ _ (GroupGain.Prefix.nested h)

theorem invoice_diff {i j : ℕ} (h : i ≤ j) :
    invoice p μ O i - invoice p μ O j =
      ∑ V ∈ (R A Y i).parts, Step.profit (μ.prod p.law) O (R A Y j) V := by
  rw [← Dictionary.MetricCode.parent_information,cmi_symm,cmi,Cells.pair_comm,
    absorbed (GroupGain.Prefix.nested h)]
  rfl

theorem paid_row {J : Type*} [Fintype J] (Q : J → Cells (Y × Path A)) {i l D : ℕ} {weight : Path A → ℝ} {reward : ℝ}
    (depends : Depends i weight)
    (bounds : ∀ w, 0 ≤ weight w ∧ weight w ≤ D)
    (paid : ∀ w, 0 < weight w → ∃ j,
      reward * p.law.real (cylinder 0 (block 0 i w)) ≤
      Step.profit (μ.prod p.law) (Q j) (R A Y (i+l)) (univ ×ˢ cylinder 0 (block 0 i w))) :
    reward * (∫ w, weight w ∂p.law) ≤
      D * (∑ j, (invoice p μ (Q j) i - invoice p μ (Q j) (i+l))) := by
  let ν := μ.prod p.law
  let f : Y × Path A → ℝ := fun z => weight z.2
  have known : (R A Y i).Known f := fun _ _ h => depends h
  have it := known.integrable ν
  have proj : (∫ z, f z ∂ν) = ∫ w, weight w ∂p.law := by
    rw [integral_prod _ it]
    simp only [f,integral_const,probReal_univ,one_smul]
  rw [← proj,← setIntegral_univ,(R A Y i).integral_sum ν MeasurableSet.univ it]
  simp only [invoice_diff p μ _ (Nat.le_add_right i l)]
  rw [Finset.sum_comm (s := Finset.univ),Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun V hv => ?_
  obtain ⟨z,rfl⟩ := (R A Y i).represented hv
  have eq : EqOn f (fun _ => weight z.2) ((R A Y i).atPoint z) :=
    fun t ht => known z t ht
  have nn (j : J) (_ : j ∈ Finset.univ) := Step.profit_nonneg ν ((R A Y i).meas z) (Q j) (R A Y (i+l))
  rw [univ_inter,setIntegral_congr_fun ((R A Y i).meas z) eq,setIntegral_const,
    smul_eq_mul,R_at,measureReal_prod_prod,probReal_univ,one_mul,← mul_assoc]
  simp only [R_at] at nn
  obtain ⟨lo,hi⟩ := bounds z.2
  rcases lo.eq_or_lt with hz|pos
  · rw [← hz, mul_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg nn)
  obtain ⟨j,hj⟩ := paid z.2 pos
  exact (mul_le_mul_of_nonneg_right (hj.trans (Finset.single_le_sum nn (Finset.mem_univ j))) lo).trans
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hi (Finset.sum_nonneg nn))

end Pulse

end CutOverlaps.Lorentz
end

/-! The information budget over overlapping windows and an arbitrary finite set of candidate observations. Each parent can choose its own best selector. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts
open CutOverlaps.Step CutOverlaps.GroupGain.Prefix
namespace Pulse
open Cells
variable {Y : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [MeasurableSpace Y] (p : Process A) (μ : Measure Y) [IsProbabilityMeasure μ]
    (O : Cells (Y × Path A))

variable {J : Type*} [Fintype J] (Q : J → Cells (Y × Path A))

theorem total [Nonempty A] {m l D b : ℕ} {weight : ℕ → Path A → ℝ} {money : ℝ}
    (hb : m + l ≤ b)
    (seen : ∀ j < m, Depends (j+1) (weight j))
    (bounds : ∀ j < m, ∀ w, 0 ≤ weight j w ∧ weight j w ≤ D)
    (paid : ∀ j < m, ∀ w, 0 < weight j w → ∃ i,
      money * p.law.real (cylinder 0 (block 0 (j+1) w)) ≤
      Step.profit (μ.prod p.law) (Q i) (R A Y (j+1+l))
        (univ ×ˢ cylinder 0 (block 0 (j+1) w))) :
    money * (∫ w, ∑ j ∈ Finset.range m, weight j w ∂p.law) ≤
      D * (l : ℝ) * ∑ i, (invoice p μ (Q i) 0 - invoice p μ (Q i) b) := by
  have it (j : ℕ) (hj : j ∈ Finset.range m) :=
    (seen j (Finset.mem_range.mp hj)).integrable p.law
  have rows (j : ℕ) (hj : j ∈ Finset.range m) := by
    have h := Finset.mem_range.mp hj
    exact paid_row p μ Q (seen j h) (bounds j h) (paid j h)
  rw [integral_finset_sum _ it,Finset.mul_sum]
  refine (Finset.sum_le_sum rows).trans ?_
  rw [←Finset.mul_sum,Finset.sum_comm,mul_assoc,Finset.mul_sum (a := (l:ℝ))]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    GroupGain.Prefix.windows (invoice_anti p μ (Q i)) hb) (Nat.cast_nonneg _)

variable [Nonempty A]

theorem edge_payment (hp : p.Positive) {κ γ : ℝ} {j l : ℕ}
    (hκ : 0 < κ) (hγ : 0 < γ) (cap : γ ≤ 1)
    (P : Word A j) (good : p.good l κ P) (u v : Word A l)
    {g : Y × Path A → ℝ} (known : O.Known g) (range : ∀ z, g z ∈ Icc 0 1)
    (clear : ∀ w ∈ cylinder 0 P ∩ cylinder j u, ∀ z ∈ cylinder 0 P ∩ cylinder j v,
      γ ≤ (∫ y, g (y,z) ∂μ) - (∫ y, g (y,w) ∂μ)) :
    Step.reward κ γ * p.law.real (cylinder 0 P) ≤
      Step.profit (μ.prod p.law) O (R A Y (j+l)) (univ ×ˢ cylinder 0 P) := by
  haveI : Nonempty Y := nonempty_of_isProbabilityMeasure μ
  have m := cylinder_measurable 0 P
  have sub (r : Word A l) : (univ : Set Y) ×ˢ (cylinder 0 P ∩ cylinder j r) ⊆
      univ ×ˢ cylinder 0 P := fun _ h => ⟨h.1,h.2.1⟩
  have vol (D : Set (Path A)) : (μ.prod p.law).real (univ ×ˢ D) = p.law.real D := by
    rw [measureReal_prod_prod,probReal_univ,one_mul]
  have mass (r : Word A l) : κ * (μ.prod p.law).real (univ ×ˢ cylinder 0 P) ≤
      (μ.prod p.law).real (univ ×ˢ (cylinder 0 P ∩ cylinder j r)) := by
    rw [vol,vol]
    exact good r
  have pos (r : Word A l) := (mul_pos hκ (p.cylinder_pos hp P)).trans_le (good r)
  rw [←vol (cylinder 0 P)]
  refine Step.profit_pair _ (MeasurableSet.univ.prod m)
    (Step.continuation_part P u) (Step.continuation_part P v) (sub u) (sub v)
    hκ hγ cap (mass u) (mass v) known range ?_
  have it := known.integrable (μ.prod p.law)
  rw [Step.mean_product it,Step.mean_product it]
  exact Step.mean_gap it.integral_prod_right (m.inter (cylinder_measurable j u))
    (m.inter (cylinder_measurable j v)) (pos u) (pos v) clear

end Pulse

end CutOverlaps.Lorentz
end

/-! Aggregate all good crossing prefixes without forming variable-length stopped partitions. The actual information budgets use deterministic prefix lengths. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts CutOverlaps.GroupGain.Prefix CutOverlaps.Continuations
open CutOverlaps.Phase
namespace Pulse
open Cells
variable {Y : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    [MeasurableSpace Y] (p : Process A) (μ : Measure Y) [IsProbabilityMeasure μ]
    {J : Type*} [Fintype J] (Q : J → Cells (Y × Path A))
variable {b m l D : ℕ} {s : Path A → ℕ → ℝ} {β κ ε money : ℝ}

def price (b : ℕ) := ∑ i, (invoice p μ (Q i) 0 - invoice p μ (Q i) b)

omit [Nonempty A] in
theorem price_nn (b : ℕ) : 0 ≤ price p μ Q b :=
  Finset.sum_nonneg fun i _ => sub_nonneg.mpr (invoice_anti p μ (Q i) (Nat.zero_le _))

theorem collect {U : Finset ℕ} (cost : 0 < money) (hb : m+l ≤ b)
    (seen : ∀ i, Depends i (fun w => s w i)) (slow : ∀ w, Drop (s w) D)
    (pos : 0 ≤ β)
    (start : ∀ w : Path A, ∀ u ∈ U, β * period u < s w 0)
    (finish : ∀ w : Path A, ∀ u ∈ U, s w m ≤ β * period u)
    (tail : ∀ n, p.law.real (prefixEvent (b := n) (fun v => ¬ p.good l κ v)) ≤ ε)
    (paid : ∀ j < m, ∀ w, p.good l κ (block 0 (j+1) w) → ∀ u ∈ U, Cross (s w) β j u → ∃ i,
      money * p.law.real (cylinder 0 (block 0 (j+1) w)) ≤
      Step.profit (μ.prod p.law) (Q i) (R A Y (j+1+l)) (univ ×ˢ cylinder 0 (block 0 (j+1) w))) :
    money * (U.card - D*(m*ε)) ≤ D * (l:ℝ) * price p μ Q b := by
  apply (mul_le_mul_of_nonneg_left (frequency seen slow pos start finish tail) cost.le).trans
  refine total p μ Q hb (fun j _ => weight_seen seen j)
    (fun j _ => weight_bounds slow pos j) ?_
  intro j hj w hw
  obtain ⟨g,u,hu,hit⟩ := weight_pos hw
  exact paid j hj w g u hu hit

end Pulse

end CutOverlaps.Lorentz
end

/-! Count deficient increments with only a fixed loss at both endpoints. The result is affine in the deficit so one can average over labels directly. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory CutOverlaps.Angles CutOverlaps.Phase CutOverlaps.Components Filter Topology
namespace Pulse
variable {ι : Type*} [Fintype ι]
variable {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]

open Cells
variable (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ι → ℝ)

def H (n : ℕ) := Cells.entropy μ univ (grid n f) (blank X)
def Hstep (k n : ℕ) := Cells.entropy μ univ (grid (n+k) f) (grid n f)

omit [Fintype ι] in
theorem increments {i j : ℕ} (h : i ≤ j) :
    Cells.entropy μ univ (grid j f) (grid i f) = H μ f j - H μ f i := by
  have e := slice_chain μ MeasurableSet.univ (grid i f) (grid j f) (blank X)
  rw [Cells.pair_comm,absorbed (grid_refines f h),pair_unit] at e
  exact eq_sub_of_add_eq' e.symm

omit [Fintype ι] in
theorem H_mono : Monotone (H μ f) := by
  intro i j h
  apply sub_nonneg.mp
  rw [←increments μ f h]
  exact entropy_nonneg _ MeasurableSet.univ _ _

omit [Fintype ι] in
theorem sum_step (o k d N : ℕ) (room : o+d+k ≤ N) :
    (∑ n ∈ Finset.range d, Hstep μ f k (o+n)) ≤ k * H μ f N := by
  have e : ∀ n, Hstep μ f k (o+n) = H μ f (o+(n+k)) - H μ f (o+n) := by
    intro n
    rw [Hstep,increments μ f (Nat.le_add_right _ _),add_assoc]
  simp only [e]
  rw [Dictionary.Ledger.slide (fun i => H μ f (o+i)) k d]
  have t : ∀ i ∈ Finset.range k, H μ f (o+(d+i)) - H μ f (o+i) ≤ H μ f N := by
    intro i hi
    have r := Finset.mem_range.mp hi
    exact (sub_le_self _ (entropy_nonneg _ MeasurableSet.univ _ _)).trans
      (H_mono μ f (by omega))
  exact (Finset.sum_le_sum t).trans_eq (by simp)

def poor (r : ℝ) (o k d : ℕ) :=
  ((Finset.range d).filter fun i => Hstep μ f k (o+i) ≤ r*k).image (fun i => o+i)

omit [Fintype ι] [IsProbabilityMeasure μ] in
theorem poor_has {o k d u : ℕ} {r : ℝ} (h : u ∈ poor μ f r o k d) :
    o ≤ u ∧ u < o+d ∧ Hstep μ f k u ≤ r*k := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) _,
    (Finset.mem_filter.mp hi).2⟩

omit [Fintype ι] in
theorem deficiency (o k d N : ℕ) (r : ℝ) (hk : 0 < k) (room : o+d+k ≤ N) :
    r*d ≤ H μ f N + r*(poor μ f r o k d).card := by
  have a (i : ℕ) (_ : i ∈ Finset.range d) : r*k ≤ Hstep μ f k (o+i) +
      if Hstep μ f k (o+i) ≤ r*k then r*k else 0 := by
    split
    · exact le_add_of_nonneg_left (entropy_nonneg _ MeasurableSet.univ _ _)
    next h => rw [add_zero]; exact (not_le.mp h).le
  have t := Finset.sum_le_sum a
  rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,nsmul_eq_mul] at t
  rw [poor,Finset.card_image_of_injective _ (add_right_injective o)]
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hk : (0:ℝ) < k)
  linarith only [t,sum_step μ f o k d N room]

end Pulse

end CutOverlaps.Lorentz
end

/-! Replace an arbitrary representative of the realized global cell in a bounded local test. Both directions of the gap are allowed since two continuations can be exchanged. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts CutOverlaps.GroupGain.Prefix
open CutOverlaps.Phase
namespace Pulse
open Motion Cells
variable {Y : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    [MeasurableSpace Y] (p : Process A) (μ : Measure Y) [IsProbabilityMeasure μ]
    (O : Cells (Y × Path A))
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {b m j l k n : ℕ} {κ γ : ℝ}

def pick {Ω : Type*} [MeasurableSpace Ω] (C : Cells Ω) (z : Ω) : Ω :=
  Classical.choose (show (C.atPoint z).Nonempty from ⟨z,C.mem z⟩)

theorem picked {Ω : Type*} [MeasurableSpace Ω] (C : Cells Ω) (z : Ω) :
    pick C z ∈ C.atPoint z :=
  Classical.choose_spec (show (C.atPoint z).Nonempty from ⟨z,C.mem z⟩)

theorem same_pick {Ω : Type*} [MeasurableSpace Ω] (C : Cells Ω) {z t : Ω}
    (h : t ∈ C.atPoint z) : pick C t = pick C z := by
  unfold pick
  congr 1
  exact C.stable h

variable [Finite Y] [MeasurableSingletonClass Y]

theorem close_mean {f g : Y → ℝ} {r : ℝ} (e : ∀ y, |f y-g y| ≤ r) :
    |(∫ y, f y ∂μ) - ∫ y, g y ∂μ| ≤ r := by
  rw [←integral_sub Integrable.of_finite Integrable.of_finite]
  exact abs_integral_le_integral_abs.trans ((integral_mono Integrable.of_finite
    (integrable_const _) e).trans_eq ((integral_const _).trans (by rw [probReal_univ,one_smul])))

theorem two_edges (hp : p.Positive) (hκ : 0 < κ) (hγ : 0 < γ) (cap : γ ≤ 1)
    (P : Word A j) (good : p.good l κ P) (u v : Word A l)
    {g : Y × Path A → ℝ} (known : O.Known g) (range : ∀ z, g z ∈ Icc 0 1)
    (F G : Y → ℝ) (gap : γ < |(∫ y, F y ∂μ) - (∫ y, G y ∂μ)|)
    (left : ∀ w ∈ cylinder 0 P ∩ cylinder j u, ∀ y, |g (y,w)-F y| ≤ γ/4)
    (right : ∀ w ∈ cylinder 0 P ∩ cylinder j v, ∀ y, |g (y,w)-G y| ≤ γ/4) :
    Step.reward κ (γ/2) * p.law.real (cylinder 0 P) ≤
      Step.profit (μ.prod p.law) O (R A Y (j+l)) (univ ×ˢ cylinder 0 P) := by
  have unit : γ/2 ≤ 1 := by linarith only [cap]
  rcases lt_abs.mp gap with pos|neg
  · apply edge_payment p μ O hp hκ (half_pos hγ) unit P good v u known range
    intro w hw z hz
    linarith only [pos,(abs_le.mp (close_mean μ (right w hw))).2,
      (abs_le.mp (close_mean μ (left z hz))).1]
  apply edge_payment p μ O hp hκ (half_pos hγ) unit P good u v known range
  intro w hw z hz
  linarith only [neg,(abs_le.mp (close_mean μ (left w hw))).2,
    (abs_le.mp (close_mean μ (right z hz))).1]

end Pulse

end CutOverlaps.Lorentz
end

/-! An affine information inequality valid for the conditionally sampled hidden string. The selector is summed outside the prefix tree. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts CutOverlaps.GroupGain.Prefix CutOverlaps.Continuations
open CutOverlaps.Phase
namespace Pulse
open Cells
variable {Y : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    [MeasurableSpace Y] (p : Process A) (μ : Measure Y) [IsProbabilityMeasure μ]
    {J : Type*} [Fintype J] (Q : J → Cells (Y × Path A))
variable {b m l D : ℕ} {s : Path A → ℕ → ℝ} {β κ ε money : ℝ}

variable [MeasurableSingletonClass Y] [Finite Y]

def fee (r money : ℝ) (D l : ℕ) := r * (D:ℝ) * l / money

theorem budget {ι : Type*} (f : Y → ι → ℝ) {o k d N : ℕ} {r : ℝ}
    (cost : 0 < money) (rate : 0 ≤ r) (pk : 0 < k) (window : o+d+k ≤ N)
    (hb : m+l ≤ b)
    (seen : ∀ i, Depends i (fun w => s w i)) (slow : ∀ w, Drop (s w) D)
    (pos : 0 ≤ β)
    (start : ∀ w : Path A, ∀ u ≥ o, β * period u < s w 0)
    (finish : ∀ w : Path A, ∀ u ≤ N, s w m ≤ β * period u)
    (tail : ∀ n, p.law.real (prefixEvent (b := n) (fun v => ¬ p.good l κ v)) ≤ ε)
    (paid : ∀ j < m, ∀ w, p.good l κ (block 0 (j+1) w) →
      ∀ u, o ≤ u → u < o+d → Hstep μ f k u ≤ r*k → Cross (s w) β j u → ∃ i,
      money * p.law.real (cylinder 0 (block 0 (j+1) w)) ≤
      Step.profit (μ.prod p.law) (Q i) (R A Y (j+1+l)) (univ ×ˢ cylinder 0 (block 0 (j+1) w))) :
    r*d ≤ H μ f N + r * (D*(m*ε)) + fee r money D l * price p μ Q b := by
  have low := deficiency μ f o k d N r pk window
  have up := collect p μ Q (U := poor μ f r o k d) cost hb seen slow pos
    (fun w u hu => start w u (poor_has μ f hu).1)
    (fun w u hu => finish w u (by have := (poor_has μ f hu).2.1; omega)) tail
    (fun j hj w good u hu => paid j hj w good u (poor_has μ f hu).1
      (poor_has μ f hu).2.1 (poor_has μ f hu).2.2)
  apply low.trans
  rw [add_assoc,add_le_add_iff_left,←sub_le_iff_le_add',fee,div_mul_eq_mul_div,le_div_iff₀ cost]
  linarith only [mul_le_mul_of_nonneg_left up rate]

end Pulse

end CutOverlaps.Lorentz
end
