import CutOverlaps.FinalTarget
import CutOverlaps.TestedCharge

/-! The first-return test is needed only when at least two
targets remain. A single target is already resolved by Z even
without a lower Lipschitz estimate. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts DependentOverlaps.Reveal
namespace CutOverlaps

variable {A α β : Type*} [MeasurableSpace A] [Fintype α] [DecidableEq α]

def Geometry.empty {n a h K s k l : ℕ} {q : α → ℝ} {r : ℝ}
    {X : Path A → α} {V : Path A → β} {D : Set (Path A)} {U H : Cells (Path A)}
    (hr : 0 ≤ r) (none : H.refines U) : Geometry n a h K s k l q r X V D U H where
  returns _ _ _ := False
  tests := {
    test := fun _ _ _ => ∅
    sections := by
      intro t w v J _ x
      simpa [fiber] using pow_nonneg hr J.card }
  start _ _ _ := id
  finish x _ hv := False.elim (hv.2.2 (none x hv.2.1))
  detects x _ hv := False.elim (hv.2.2 (none x hv.2.1))

namespace Components

variable {M ι : Type*} [Monoid M] [MetricSpace M] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {f : A → M}
    {c D n s i l : ℕ}

theorem single_known (hc : 0 < c) (hm : Fintype.card A ≤ n) (big : 2 ≤ n) :
    (Z f c n s 0).refines ((Q f c n).reading 1) := by
  intro y x hx
  have z := close_Z hx
  rw [pow_zero,show spanLength n s 1 = n by simp [spanLength]] at z
  have b : 4 ≤ scale c n 0 := by
    have lo := width_long hc n 0
    have a : (2:ℝ) ≤ width c n 0 := by exact_mod_cast big.trans lo
    unfold scale
    linarith only [a,twice (width c n 0)]
  by_contra ne
  have bad := apart_finer (f := f) (i := 0) hc hm ne
  exact bad.not_ge (z.trans (tolerance_anti
    (by linarith only [enough b,sq_nonneg (scale c n 0)])))

variable {p : Process A} {ν : ι → Measure (Future A)}
    {ε η r : ℝ} {a h K : ℕ} {q : α → ℝ} {X : Path A → α} {V : Path A → β}

theorem all_positions (e : Ends p ν ε η) (j : ℕ → ι)
    (lower : InverseBound f D) (hc : 0 < c) (hk : K+1 ≤ c)
    (hm : Fintype.card A ≤ n) (big : 2 ≤ n) (hd : D ≤ n) (hr : 0 ≤ r)
    (earlier : ∀ u, u+1 < 2^i →
      Nonempty (e.returnData (Q f c n) (productLabel f n) (Z f c n ((K+1)*n))
        a h K c j i u q r X V)) (hl : l < 2^i) :
    Nonempty (e.returnData (Q f c n) (productLabel f n) (Z f c n ((K+1)*n))
      a h K c j i l q r X V) := by
  rcases lt_or_eq_of_le (show l+1 ≤ 2^i from hl) with lt|eq
  · exact earlier l lt
  · have hs : n ≤ (K+1)*n := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hs' := Nat.mul_le_mul_right n hk
    exact ⟨Geometry.empty hr (fun _ _ hx => last_known lower hc hs hs' hm big hd eq hx)⟩

end Components
end CutOverlaps
