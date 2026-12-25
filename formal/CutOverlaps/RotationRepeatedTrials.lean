import CutOverlaps.RotationShuffle
import MobiusOverlaps.Replacement

/-! Count only the first m hits. Their expected number is at most m,
independently of how the future tests are chosen. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Refresh
open Forecast Independent
variable {Ω : Type*} (F : ℕ → Set Ω) {m n : ℕ} {x y : Ω}

def count (n : ℕ) (x : Ω) := ((Finset.range n).filter fun i => x ∈ F i).card

def few (m n : ℕ) := {x | count F n x < m}

def paid (m i : ℕ) := F i ∩ few F m i

theorem count_mono (le : m ≤ n) (x : Ω) : count F m x ≤ count F n x :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono le))

theorem count_succ (n : ℕ) (x : Ω) :
    count F (n+1) x = count F n x + if x ∈ F n then 1 else 0 := by
  unfold count
  rw [Finset.range_add_one,Finset.filter_insert]
  split
  · exact Finset.card_insert_of_notMem (by simp)
  exact (Nat.add_zero _).symm

theorem paid_sum (m n : ℕ) (x : Ω) :
    ∑ i ∈ Finset.range n, Ballot.mark (paid F m i) x = (min m (count F n x) : ℕ) := by
  induction n with
  | zero => simp [count]
  | succ i ih =>
    rw [Finset.sum_range_succ,ih,count_succ]
    by_cases hy : x ∈ F i
    · rw [if_pos hy]
      by_cases low : count F i x < m
      · have hit : x ∈ paid F m i := ⟨hy,low⟩
        rw [Ballot.mark_value hit,min_eq_right low.le,min_eq_right low,Nat.cast_add,Nat.cast_one]
      have miss : x ∉ paid F m i := fun h => low h.2
      simp only [Ballot.mark,indicator_of_notMem miss,add_zero]
      rw [min_eq_left (le_of_not_gt low),min_eq_left (by omega)]
    have miss : x ∉ paid F m i := fun h => hy h.1
    simp only [Ballot.mark,indicator_of_notMem miss,if_neg hy,add_zero]

variable [MeasurableSpace Ω]

theorem paid_budget (μ : Measure Ω) [IsProbabilityMeasure μ] (m n : ℕ)
    (meas : ∀ i, MeasurableSet (paid F m i)) :
    ∑ i ∈ Finset.range n, μ.real (paid F m i) ≤ m := by
  have it (i) (_ : i ∈ Finset.range n) := Ballot.mark_int μ (meas i)
  have le : ∀ x, ∑ i ∈ Finset.range n, Ballot.mark (paid F m i) x ≤ m := by
    intro x
    rw [paid_sum]
    exact Nat.cast_le.mpr (min_le_left _ _)
  have h := integral_mono (integrable_finset_sum _ it) (integrable_const (m:ℝ)) le
  rw [integral_finset_sum _ it,integral_const,probReal_univ,one_smul] at h
  exact (Finset.sum_congr rfl (fun i _ => (Ballot.mark_mean μ (meas i)).symm)).trans_le h

end Refresh
end CutOverlaps.Dictionary.MetricCode
end

/-! Use an independent cut just once per charged event.
The resulting lower bound is uniform in the block length. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Refresh
open Forecast Independent
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {n b r : ℕ} {u : Word A n} {η a τ D : ℝ}
    {E : Set (Path A)} {C : Cells (Path A)}
variable {F : ℕ → Set (Path A)} {m N : ℕ} (trial : Visit.trial p b a F)

include trial

theorem few_known (m i : ℕ) : fixed (words A (b*i)) (few F m i) := by
  intro x hx y hy
  have same : count F i y = count F i x := by
    unfold count
    refine congrArg Finset.card (Finset.filter_congr fun j hj => ?_)
    have sub := Visit.nested (A := A) (Nat.mul_le_mul_left b (Finset.mem_range.mp hj))
    exact ⟨fun h => Classical.byContradiction fun no => (trial j).1.compl x no (sub x hy) h,
      fun h => (trial j).1 x h (sub x hy)⟩
  exact same.trans_lt (show count F i x < m from hx)

theorem paid_meas (m i : ℕ) : MeasurableSet (paid F m i) :=
  (trial i).1.meas.inter (few_known p trial m i).meas

theorem charge (m i : ℕ) :
    a*p.law.real (few F m i) ≤ (glue (b*i) p.law p.law).real (paid F m i) := by
  let P := words A (b*i)
  let S := few F m i
  have known := few_known p trial m i
  have each (B) (hb : B ∈ P.parts) :
      a*p.law.real (S ∩ B) ≤ (glue (b*i) p.law p.law).real (paid F m i ∩ B) := by
    by_cases live : (S ∩ B).Nonempty
    · obtain ⟨x,hit,here⟩ := live
      have eq := P.eq_of_mem hb here
      have sub : B ⊆ S := fun y hy => known x hit (eq.symm ▸ hy)
      rw [inter_eq_right.mpr sub,paid,inter_assoc,inter_eq_right.mpr sub]
      exact Visit.insert p (trial i).1 (trial i).2 hb
    rw [Set.not_nonempty_iff_eq_empty.mp live,measureReal_empty,mul_zero]
    exact measureReal_nonneg
  have sum := Finset.sum_le_sum each
  rw [←Finset.mul_sum,P.mass_sum p.law known.meas,
    P.mass_sum _ (paid_meas p trial m i)] at sum
  exact sum

end Refresh
end CutOverlaps.Dictionary.MetricCode
end

/-! For a sufficiently long fixed run, any prescribed number of
successes occurs with high probability. The run length is independent
of the spacing and of the adapted choice of tests. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Refresh
open Forecast Independent
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {n b r : ℕ} {u : Word A n} {η a τ D : ℝ}
    {E : Set (Path A)} {C : Cells (Path A)}
variable {F : ℕ → Set (Path A)} {m N : ℕ} (trial : Visit.trial p b a F)

theorem often (m : ℕ) (pa : 0 < a) (pe : 0 < η) :
    ∀ᶠ N in atTop, ∀ b : ℕ, ∀ F : ℕ → Set (Path A), Visit.trial p b a F →
      p.law.real (few F m N) ≤ η := by
  have live := half_pos (mul_pos pa pe)
  obtain ⟨D,big,cost⟩ := p.one_cut (id : ℤ → ℤ) _ live
  have pd := zero_lt_one.trans_le big
  filter_upwards [Book.absorbs live (D*m + 1)] with N enough
  intro b F all
  by_contra! large
  have one (i : ℕ) (hi : i ∈ Finset.range N) :
      a*η/2 ≤ D*p.law.real (paid F m i) := by
    have sub : few F m N ⊆ few F m i :=
      fun x hx => lt_of_le_of_lt (count_mono F (Finset.mem_range.mp hi).le x) hx
    have lo := mul_le_mul_of_nonneg_left (large.le.trans
      (measureReal_mono sub (measure_ne_top p.law _))) pa.le
    have high := charge p all m i
    rw [glue_joint] at high
    have limit := high.trans ((cost (b*i : ℕ)).event pd.le live.le (paid_meas p all m i))
    linarith only [lo,limit]
  have total := Finset.sum_le_sum one
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←Finset.mul_sum] at total
  have endCost := paid_budget F p.law m N (paid_meas p all m)
  linarith only [total,enough,mul_le_mul_of_nonneg_left endCost pd.le]

def events (b : ℕ) (E : Set (Path A)) (i : ℕ) :=
  MobiusOverlaps.Cuts.shift (b*i : ℕ) ⁻¹' E

theorem events_trial (known : fixed (words A b) E) (cheap : a ≤ p.law.real E) :
    Visit.trial p b a (events b E) := by
  intro i
  constructor
  · intro x hx y hy
    have eq : block 0 (b*(i+1)) y = block 0 (b*(i+1)) x := hy
    refine known _ hx ?_
    change block 0 b (MobiusOverlaps.Cuts.shift (b*i : ℕ) y) =
      block 0 b (MobiusOverlaps.Cuts.shift (b*i : ℕ) x)
    funext k
    have same := congrFun eq ⟨k.val+b*i,by rw [Nat.mul_add,Nat.mul_one];omega⟩
    simpa only [MobiusOverlaps.Cuts.block,MobiusOverlaps.Cuts.shift,Nat.cast_add,
      Nat.cast_zero,zero_add] using same
  intro x
  refine ⟨E,cheap,fun z hz => known z hz ?_⟩
  change block 0 b (MobiusOverlaps.Cuts.shift (b*i : ℕ) (joinAt (b*i) (x,z))) = block 0 b z
  exact funext fun j => fresh_tail _ _ _ _ (by simp)

theorem positions (m : ℕ) (pa : 0 < a) (pe : 0 < η) :
    ∀ᶠ N in atTop, ∀ b : ℕ, ∀ E : Set (Path A), fixed (words A b) E → a ≤ p.law.real E →
      p.law.real (few (events b E) m N) ≤ η :=
  (often p m pa pe).mono fun _ h b _ known le => h b _ (events_trial p known le)

end Refresh
end CutOverlaps.Dictionary.MetricCode
end
