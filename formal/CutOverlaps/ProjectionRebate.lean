import CutOverlaps.ProjectionActive

/-! The honest full-dimensional rebate is dominated by the cost of
the real packet endpoint. Conditioning on all other rows loses at
most one carry bit per coordinate. -/

noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Packet
open Transfer Cells

variable {E K F : Type*} [Fintype K] {m : ℕ}
    [MeasurableSpace F] [MeasurableSingletonClass F] [Fintype F]
    (P : Measure F) [IsProbabilityMeasure P] (X : F → Space K)
    (p : Fin m → Law E) (Y : Fin m → E → Space K)

theorem unshift_rebate (t k : ℕ) (v : Space K) :
    H P k X ≤ onePrice P X p Y t k v + Fintype.card K := by
  let g (z : Samples p) := v + (2:ℝ)^t • old p Y z
  let A (z : F × Samples p) := g z.2
  let B (z : F × Samples p) := X z.1
  let Q := P.prod (Narrow.copies p)
  have ind : Separate Q (observation k B) (label A) := by
    intro z
    rw [Set.inter_comm,mul_comm]
    exact independent_labels P (Narrow.copies p) (fun x => mesh (2^k) (X x)) g z
  have h := ind.zero
  rw [cmi,pair_unit] at h
  have r : (label A).refines (blank _) := by
    intro x
    rw [blank_at]
    exact Set.subset_univ _
  let C := fun z => A z + B z
  have e : onePrice P X p Y t k v = H Q k C := by
    unfold onePrice
    refine congrArg (H Q k) (funext fun z => ?_)
    unfold C A B g combined
    abel
  have f : H Q k B = H P k X :=
    fst_price P (Narrow.copies p) (fun x => (Natural.grid K).cell k (X x))
  rw [e,←f,read_price,read_price]
  have b := entropy_mono Q MeasurableSet.univ (observation k C) r
  have d : entropy Q Set.univ (observation k B) (label A) ≤
      entropy Q Set.univ (observation k C) (label A) + Fintype.card K := known_noise Q A B k
  linarith only [b,d,h]

end CutOverlaps.Dictionary.Packet

open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A))

open Packet
variable (θ : K → Fin 3) (k : ℕ) (δ : ℝ)

variable (t : ℕ) (x : Samples q)

theorem rebate_top :
    a.rebate s c q θ k t x ≤
      (if (a.frames s c).interior q k t x then a.outlay s c q θ k t x else 0) +
        Fintype.card K := by
  let w := a.frames s c
  by_cases hi : w.interior q k t x
  · obtain ⟨j,h⟩ := interior_iff.mp hi
    let r := w.currentRows q θ t x
    let v := a.anchor s c q θ t x j
    let O := w.old q t x
    let Y := w.field q x
    have z := unshift_rebate (r j).mass (readCurrent r Y j t v)
      r (useOld Y O) t k v
    rw [joint_price r Y O j h.fresh t k v] at z
    rw [if_pos hi,h.rebate_eq θ,h.outlay_eq θ,←w.match_end,←terminal_eq]
    exact z
  have reb : a.rebate s c q θ k t x = 0 :=
    a.live_blank s c q k t x hi (fun j u z => a.debit s c q θ k u z j)
  rw [reb,if_neg hi]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

end CutOverlaps.Dictionary.Layout
