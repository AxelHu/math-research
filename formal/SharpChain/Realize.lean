import SharpChain.WitnessAppend
import SharpChain.Plane
import SharpChain.Antichain

/-! Every path in the two optimization problems is realized in a
finite lattice by genuine rank-two and rank-three pieces. -/

noncomputable section
namespace SharpChain.Profile

open scoped Classical
variable {W : ℕ → ℕ} {d c k : ℕ} {s : ℝ}

theorem Allocation.realize (h : Allocation W k 0 d c s) (hk : 1 ≤ k)
    (hw : ∀ j, 1 ≤ j → j < d → 21 ≤ W j) : Nonempty (Witness W d c s) := by
  induction h with
  | empty => exact ⟨Witness.singleton W⟩
  | @two j n s m _ hm hh ih =>
    obtain ⟨U⟩ := ih fun l hl hl' => hw l hl (by omega)
    exact ⟨U.append (Witness.antichain (fun i => W (j+i)) m (by omega) hh)⟩
  | @three j n s _ ih =>
    obtain ⟨U⟩ := ih fun l hl hl' => hw l hl (by omega)
    exact ⟨U.append (Plane.witness (fun i => W (j+i))
      (hw (j+1) (by omega) (by omega)) (hw (j+2) (by omega) (by omega)))⟩

theorem Tiling.realize (h : Tiling W d s)
    (hw : ∀ j, 1 ≤ j → j < d → 21 ≤ W j) :
    ∃ c, Nonempty (Witness W d c s) := by
  induction h with
  | empty => exact ⟨0,⟨Witness.singleton W⟩⟩
  | @two j s _ ih =>
    obtain ⟨n,⟨U⟩⟩ := ih fun l hl hl' => hw l hl (by omega)
    have := hw (j+1) (by omega) (by omega)
    exact ⟨n+W (j+1),⟨U.append (Witness.antichain (fun i => W (j+i)) (W (j+1))
      (by omega) le_rfl)⟩⟩
  | @three j s _ ih =>
    obtain ⟨n,⟨U⟩⟩ := ih fun l hl hl' => hw l hl (by omega)
    exact ⟨n+42,⟨U.append (Plane.witness (fun i => W (j+i))
      (hw (j+1) (by omega) (by omega)) (hw (j+2) (by omega) (by omega)))⟩⟩

namespace Witness

variable (U : Witness W d c s)

theorem inside_card : (internalSupport U.S U.w).card = c := by
  have he : internalSupport U.S U.w = U.S := by
    refine Finset.filter_true_of_mem ?_
    intro x hx
    have hi := U.inside x hx
    refine ⟨?_,?_,U.pos x hx⟩
    · intro h
      rw [h,U.low] at hi
      omega
    intro h
    rw [h,U.high] at hi
    omega
  rw [he,U.size]

theorem positive_width (j : ℕ) (hj : 1 ≤ j) (hd : j < d) :
    (positiveLevel U.S U.r U.w (U.r ⊥+j)).card ≤ W j := by
  rw [U.low,Nat.zero_add]
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (U.width j hj hd)

end Witness
end SharpChain.Profile
