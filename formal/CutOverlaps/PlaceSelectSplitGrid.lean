import CutOverlaps.PlaceSelectSplitGap
import CutOverlaps.HistoryTailEntropy

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Split
open Cells DistinctPressure DistinctPressure.PacketGain
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {U W : List A} {a b t : ℝ} {x y : ℂ}

local notation "run" => RealMultipliers.word φ

open Tail

def axis (K : Set ℂ) (q : ℂ → ℝ) (hq : Continuous q) (v : ℕ) : Cells K :=
  if h : IsCompact K then
    Cells.byLabel (fun z : K => digit v 0 (q z.val))
      (fun t => (((hq.measurable.comp measurable_subtype_coe).add_const (0:ℝ)).div_const
        (period v)).floor (measurableSet_singleton t))
      (by
        obtain ⟨C,bound⟩ := isBounded_iff_forall_norm_le.mp (h.image hq).isBounded
        refine (Set.finite_Icc (digit v 0 (-C)) (digit v 0 C)).subset ?_
        rintro _ ⟨z,rfl⟩
        have le := bound (q z.val) (mem_image_of_mem q z.property)
        rw [Real.norm_eq_abs,abs_le] at le
        exact ⟨digit_mono _ _ le.1,digit_mono _ _ le.2⟩)
  else blank _

theorem axis_eq (compact : IsCompact K) (q : ℂ → ℝ) (hq : Continuous q) (v : ℕ) (x y : K) :
    y ∈ (axis K q hq v).atPoint x ↔ digit v 0 (q y) = digit v 0 (q x) := by
  rw [axis,dif_pos compact]
  rfl

def bins (K : Set ℂ) (v : ℕ) : Cells K :=
  (axis K Complex.re Complex.continuous_re v).pair (axis K Complex.im Complex.continuous_im v)

theorem bins_eq (compact : IsCompact K) (v : ℕ) (z w : K) :
    w ∈ (bins K v).atPoint z ↔ Lens.square v w = Lens.square v z := by
  change w ∈ (axis K Complex.re Complex.continuous_re v).atPoint z ∧
    w ∈ (axis K Complex.im Complex.continuous_im v).atPoint z ↔ _
  rw [axis_eq compact,axis_eq compact,Lens.square,
    Lens.square,Prod.mk.injEq]

theorem bins_nested (compact : IsCompact K) (le : m ≤ n) :
    (bins K n).refines (bins K m) := by
  intro z w h
  have e := Prod.mk.inj ((bins_eq compact n z w).mp h)
  exact (bins_eq compact m z w).mpr (Prod.ext (Phase.nested le e.1) (Phase.nested le e.2))

def level (μ : Measure K) (v : ℕ) := H μ (bins K v)

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {X : Cells Y} {z : Y → K}

theorem bill [IsProbabilityMeasure μ] (compact : IsCompact K) (me : Measurable z)
    (near : ∀ x y, y ∈ X.atPoint x → dist (z x:ℂ) (z y) ≤ period n) :
    entropy μ univ ((bins K n).read me) X ≤ 2*three := by
  let R := (axis K Complex.re Complex.continuous_re n).read me
  let J := (axis K Complex.im Complex.continuous_im n).read me
  have eq : (bins K n).read me = R.pair J := Cells.ext fun _ => rfl
  rw [eq,slice_chain μ MeasurableSet.univ,two_mul]
  apply add_le_add
  · refine fixed_bill (f := fun x => (z x:ℂ).re) (v := n) (θ := 0) μ
      (fun x y => axis_eq compact _ Complex.continuous_re n (z x) (z y)) ?_
    intro x y h
    exact (Complex.abs_re_le_norm ((z x:ℂ) - z y)).trans
      ((dist_eq_norm _ _).symm.le.trans (near x y h))
  refine fixed_bill (f := fun x => (z x:ℂ).im) (v := n) (θ := 0) μ
    (fun x y => axis_eq compact _ Complex.continuous_im n (z x) (z y)) ?_
  intro x y h
  exact (Complex.abs_im_le_norm ((z x:ℂ) - z y)).trans
    ((dist_eq_norm _ _).symm.le.trans (near x y h.1))

theorem charge_level [IsProbabilityMeasure μ] (compact : IsCompact K)
    {ρ : Measure K} (mp : MeasurePreserving z μ ρ)
    (near : ∀ x y, y ∈ X.atPoint x → dist (z x:ℂ) (z y) ≤ period n) :
    level ρ n ≤ H μ X + 2*three := by
  rw [level,←pull mp]
  exact (expense _ X).trans (add_le_add le_rfl (bill compact mp.measurable near))

theorem record {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (ν : Measure B) [IsProbabilityMeasure ν] (μ : Measure K) [IsProbabilityMeasure μ] :
    H (ν.prod μ) ((Dictionary.label (id : B → B)).read measurable_fst) =
      Dictionary.price ν id := by
  have h : MeasurePreserving Prod.fst (ν.prod μ) ν := ⟨measurable_fst,Measure.fst_prod⟩
  exact pull h _

end Split

end CutOverlaps.History.Sets
