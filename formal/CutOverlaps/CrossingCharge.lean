import CutOverlaps.CrossingTag

/-! Every active row window is controlled by a shortfall at one
deterministic letter position and one bounded overshoot. All directions
in the conditional entropy are taken on that same fixed cell. -/

noncomputable section
open Finset MeasureTheory
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet
open Transfer Cells

variable {K : Type*} [Fintype K]
variable {F : Type*} [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype F] (P : Measure F) [IsProbabilityMeasure P]
    (X : F → Space K) (k : ℕ) (δ : ℝ)

def localShortfall (α : ℝ) (C : Cells F) (x : F) :=
  let d := Kernel.sample P (C.atPoint x)
  shortfall d.mass (fun i => X (d.value i)) k δ α

theorem shortfall_nn (α : ℝ) : 0 ≤ shortfall P X k δ α := le_max_left _ _

theorem shortfall_cap {α : ℝ} (ha : 0 ≤ α) (hd : 0 ≤ δ) :
    shortfall P X k δ α ≤ (α+2*δ)*k := by
  refine shortfall_le P X k δ (by positivity) ?_ ?_
  · have nn : 0 ≤ H P k X := entropy_nonneg _ MeasurableSet.univ _ _
    linarith only [nn,mul_nonneg hd (Nat.cast_nonneg k)]
  intro u _
  have nn : 0 ≤ H P k (fun i => project u (X i)) := entropy_nonneg _ MeasurableSet.univ _ _
  linarith only [nn,(Nat.cast_nonneg k : (0:ℝ) ≤ k)]

end CutOverlaps.Dictionary.Packet

open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A))

open Packet
variable (j : Fin m)
variable (θ : K → Fin 3)

variable (k : ℕ) (δ : ℝ) (P : Measure (Samples q)) [IsProbabilityMeasure P]
    (α : ℝ) (i d : ℕ)

def cutLoss := localShortfall P (a.suffixPoint s c q j i) k δ α
  (a.cutCells s c q j θ i d)

variable [Nonempty A] (h : ℕ) (x : Samples q)

theorem screen_difference {y z : Samples q}
    (hy : y ∈ (a.screened s c q j θ h).atPoint x)
    (hz : z ∈ (a.screened s c q j θ h).atPoint x)
    (pos : a.crossing s c q j h x = i) :
    let t := a.localTime s c q j h x
    a.remPoint s c q θ j t y - a.remPoint s c q θ j t z =
      (2:ℝ)^t • (a.afterLetters s c q j i x).act
        (a.suffixPoint s c q j i y - a.suffixPoint s c q j i z) := by
  rw [a.screened_at,pos] at hy hz
  have hi : i ≤ a.len j := pos ▸ a.crossing_le s c q j h x
  dsimp only [remPoint,withinGrid]
  have e := hy.2.trans hz.2.symm
  unfold tag at e
  rw [e,sub_sub_sub_cancel_right,←smul_sub,sub_sub_sub_cancel_right,
    a.prefix_difference s c q j i hi hy.1 hz.1]

theorem screen_charge (norm : normalized s c) (D : ℕ) (hd : d ≤ D)
    (pos : a.crossing s c q j h x = i)
    (align : a.rowLevel s c q j i x = a.localTime s c q j h x+d)
    (live : 0 < P.real ((a.screened s c q j θ h).atPoint x)) :
    a.openLoss s c q θ k δ j P (a.crossingRow s c q j θ) h x α ≤
      a.cutLoss s c q j θ k δ P α i d x + inverseFee K D := by
  let W := a.crossingRow s c q j θ
  let q' := a.openLaw s c q θ j P W h x
  let X u := a.suffixPoint s c q j i (q'.value u)
  let Y := a.openPoint s c q θ j P W h x
  let t := a.localTime s c q j h x
  let R := a.afterLetters s c q j i x
  have e : shortfall q'.mass X k δ α = a.cutLoss s c q j θ k δ P α i d x :=
    congrArg (fun B =>
      let w := Kernel.sample P B
      shortfall w.mass (fun l => a.suffixPoint s c q j i (w.value l)) k δ α)
      (a.cut_exact s c q j θ i d h x norm pos align)
  rw [←e]
  have bd : R.level ≤ t+D := align.le.trans (Nat.add_le_add_left hd t)
  refine transfer_shortfall q'.mass X k δ α Y R t D bd ?_
  exact fun u v => a.screen_difference s c q j θ i h x
    (Kernel.supported _ _ live u) (Kernel.supported _ _ live v) pos

end CutOverlaps.Dictionary.Layout
