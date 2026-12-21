import CutOverlaps.PacketAmplify

/-! Both a remainder of any length and the initial coarse label can
be protected at bounded cost on the entire long interval. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open MeasureTheory Transfer Cells
variable {F T K : Type*} [MeasurableSpace F] [MeasurableSingletonClass F] [Fintype F]
    [MeasurableSpace T] [MeasurableSingletonClass T] [Fintype T] [Fintype K]
    (P : Measure F) [IsProbabilityMeasure P] (Q : Measure T) [IsProbabilityMeasure Q]
    (C : F → Space K) (Z : T → Space K)

omit [Fintype K] in
theorem first_free (n : ℕ) :
    Separate (P.prod Q) (observation n (fun z => C z.1)) (label (fun z => Z z.2)) := by
  intro z
  rw [Set.inter_comm,mul_comm]
  exact independent_labels P Q (fun x => mesh (2^n) (C x)) Z z

theorem increment_independent (u k : ℕ) :
    increment P u k C - 2*Fintype.card K ≤
      increment (P.prod Q) u k (fun z => C z.1 + Z z.2) := by
  have h := perturb (P.prod Q) (fun z => Z z.2) (fun z => C z.1) u k
    (first_free P Q C Z _)
  have e (n : ℕ) : H (P.prod Q) n (fun z => C z.1) = H P n C :=
    fst_price P Q (fun x => (Natural.grid K).cell n (C x))
  rw [increment,e,e] at h
  rw [show (fun z : F × T => Z z.2 + C z.1) = (fun z => C z.1 + Z z.2)
    from funext fun _ => add_comm _ _] at h
  exact h

theorem cost_independent (n : ℕ) :
    H P n C - Fintype.card K ≤ H (P.prod Q) n (fun z => C z.1 + Z z.2) := by
  let A (z : F × T) := Z z.2
  let B (z : F × T) := C z.1
  let O := observation n (fun z => A z + B z)
  have h := (first_free P Q C Z n).zero
  rw [cmi,pair_unit] at h
  have r : (label A).refines (blank _) := by intro x; rw [blank_at]; exact Set.subset_univ _
  have a := entropy_mono (P.prod Q) MeasurableSet.univ O r
  have b := known_noise (P.prod Q) A B n
  have e : H (P.prod Q) n B = H P n C :=
    fst_price P Q (fun x => (Natural.grid K).cell n (C x))
  rw [←e,read_price,show (fun z : F × T => C z.1 + Z z.2) = (fun z => A z + B z)
    from funext fun _ => add_comm _ _,read_price]
  linarith only [h,a,b]

theorem drift_cost (n : ℕ) (z : Space K) :
    H P n C - Fintype.card K ≤ H P n (fun x => z + C x) := by
  have h := known_noise P (fun _ => z) C n
  have b : label (fun _ : F => z) = blank F := by
    apply Cells.ext
    intro x
    rw [blank_at]
    ext
    exact iff_of_true rfl (Set.mem_univ _)
  rw [b] at h
  rw [read_price,read_price]
  linarith only [h]

end CutOverlaps.Dictionary.Packet
