import CutOverlaps.ReturnCounts
import CutOverlaps.TestedCharge

/-! From the finite comparison estimate to an actual test of
each rival. The two endpoint inequalities force a first return.
The tested lists do not reveal any later words. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Components
open Slots

variable {A X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {f : A → Action X} {g : Extension f Y} {D c n ℓ r a K i l : ℕ}
    {p : Process A} {ν : ι → Measure (Future A)} {ε η B c₀ : ℝ}

theorem geometry (e : Ends p ν ε η) (j : ℕ → ι) (room : Room g D)
    (base : 1 ≤ B) (hc : 0 < c) (hk : K+1 ≤ c) (covers : Covers B K c)
    (big : 8 ≤ n) (hd : D ≤ n) (hm : Fintype.card A ≤ n)
    (counts : CountsAt g B c₀ (width c n i) n ℓ r a K) (hl : l < 2^i) :
    Nonempty (e.returnData (Q f c n) (productLabel f n) (Z f c n ((K+1)*n))
      a (rawLength ℓ r) K c j i l (fair A ℓ) (attenuation c₀)
      (chosen ℓ r) (surroundings ℓ r)) := by
  let s := (K+1)*n
  let θ := shift (A := A) ((l:ℤ)*s)
  let R := fun x y => returns g B (scale c n i) n s (θ x) (θ y)
  refine ⟨⟨R,counts.tests,?_,?_,?_⟩⟩
  · intro x y h
    exact not_first base hc hm h.2.2
  · intro x y h
    exact room.finish base hc hk covers big hd hl h.2.1
  · intro x y h t len first
    have short : spanLength n s (t+2) ≤ spanLength n s (2^i) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right s (by omega)) n
    have full : spanLength n s (2^i) ≤ width c n i :=
      schedule_length (Nat.le_mul_of_pos_left _ (Nat.succ_pos K)) (Nat.mul_le_mul_right _ hk) i
    exact counts.detect (short.trans full) (successful_at h.2.1 len first)

end CutOverlaps.Components
