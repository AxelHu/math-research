import CutOverlaps.HistoryVarForced
import CutOverlaps.PacketGainRowInfo

/-! Information retained through independent concatenation. The
alphabet and label universes need not be small. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Variation
open Cells Tail Sim Module

variable {A B : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype B] [Nonempty B] {X : Type*} [Monoid X] {n m : ℕ}
    {V U : Submodule ℝ ℂ} {a : A → ℝ} {b : A → ℂ} {q : Frame A}

open DistinctPressure.PacketGain Dictionary
variable {Y Z : Type*}

def listing (L : A → Y) (n : ℕ) :=
  (label (fun w : Word A n => L ∘ w)).read (measurable_block 0 n)

omit [Nonempty A] in
theorem listing_succ (L : A → Y) (k : ℕ) :
    listing L (k+1) = (listing L k).pair (Grid.moved (symbol L) k) := by
  apply Cells.ext
  intro x
  ext y
  change L ∘ block 0 (k+1) y = L ∘ block 0 (k+1) x ↔
    L ∘ block 0 k y = L ∘ block 0 k x ∧ L (shift k y 0) = L (shift k x 0)
  simp only [funext_iff,Function.comp_apply,shift,block,Nat.cast_zero,zero_add]
  exact ⟨fun h => ⟨fun i => h i.castSucc,h (Fin.last k)⟩,fun h => Fin.lastCases h.2 h.1⟩

omit [Nonempty A] in
theorem listing_price (μ : Measure A) [IsProbabilityMeasure μ] (L : A → Y) (n : ℕ) :
    H (iid μ).μ (listing L n) = n * Dictionary.price μ L := by
  induction n with
  | zero =>
    have e : listing L 0 = blank _ := by
      apply Cells.ext
      intro x
      rw [blank_at]
      exact eq_univ_of_forall fun _ => funext fun i : Fin 0 => Fin.elim0 i
    rw [e,Nat.cast_zero,zero_mul,H]
    simp [entropy,Cells.score,pair_unit]
  | succ k ih =>
    have past : (words A k).refines (listing L k) := fun _ _ e =>
      congrArg (fun w => L ∘ w) e
    have future : Ahead (symbol L) := fun _ _ e => congrArg L (e 0 le_rfl).symm
    have step : H (iid μ).μ (Grid.moved (symbol L) k) = Dictionary.price μ L :=
      (Tail.pull ((iid μ).moves k) (symbol L)).trans (symbol_price μ L)
    rw [listing_succ,Nat.cast_succ,add_mul,one_mul,←ih,←step]
    exact paid_label (Line.independent μ) past (fresh μ future k)

def Recovers (f : A → X) (tag : A → Z) (L : A → Y) :=
  ∀ n, ∀ v w : Path A, multiply f n v = multiply f n w →
    tag ∘ block 0 n v = tag ∘ block 0 n w → L ∘ block 0 n v = L ∘ block 0 n w

theorem Recovers.bound (μ : Measure A) [IsProbabilityMeasure μ]
    {f : A → X} {tag : A → Z} {L : A → Y} (ok : Recovers f tag L) :
    entropy μ univ (label L) (label tag) ≤ (iid μ).rate f := by
  refine le_of_tendsto_of_tendsto tendsto_const_nhds ((iid μ).limit f) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let pair := fun x => (tag x,L x)
  have re : ((productLabel f n).pair (listing tag n)).refines (listing pair n) := by
    intro w v h
    have a : tag ∘ block 0 n v = tag ∘ block 0 n w := h.2
    have b := ok n v w ((product_eq f n w v).mp h.1) a
    exact funext fun i => Prod.ext (congrFun a i) (congrFun b i)
  have le := (H_mono (μ := (iid μ).μ) re).trans (H_pair _ _)
  rw [listing_price,listing_price] at le
  have eq : label pair = (label tag).pair (label L) := by
    apply Cells.ext
    intro x
    ext y
    exact Prod.mk.injEq (tag y) (L y) (tag x) (L x) |>.to_iff
  have add : Dictionary.price μ pair =
      Dictionary.price μ tag + entropy μ univ (label L) (label tag) := by
    rw [Dictionary.price,eq]
    exact H_add _ _
  rw [add] at le
  rw [le_div_iff₀ (by positivity : (0:ℝ)<n),mul_comm]
  change _ ≤ H (iid μ).μ (productLabel f n)
  linarith only [le]

end CutOverlaps.History.Sets.Variation
