import Mathlib.Order.TransfiniteIteration
import Mathlib.SetTheory.Ordinal.Arithmetic
import ChainSpectra.CompactImage
/-! All ordinal derivatives of a closed set. At a limit the tower
is the intersection of the preceding stages. -/

noncomputable section
open Order OrderDual Set Topology
namespace ChainSpectra

universe v

variable {X : Type*} [TopologicalSpace X]

def step (S : (Set X)ᵒᵈ) := toDual (ofDual S ∩ derivedSet (ofDual S))

def tower (K : Set X) (a : Ordinal.{v}) := ofDual (transfiniteIterate step a (toDual K))

@[simp] theorem tower_zero (K : Set X) : tower K (0 : Ordinal.{v}) = K := by
  exact congrArg ofDual (transfiniteIterate_bot (J := Ordinal.{v}) step (toDual K))

theorem tower_next (K : Set X) (a : Ordinal.{v}) :
    tower K (succ a) = tower K a ∩ derivedSet (tower K a) := by
  unfold tower
  rw [transfiniteIterate_succ _ _ _ (not_isMax a)]
  rfl

theorem tower_limit (K : Set X) {a : Ordinal.{v}} (ha : IsSuccLimit a) :
    tower K a = ⋂ b : Iio a, tower K b.val := by
  unfold tower
  rw [transfiniteIterate_limit _ _ _ ha]
  rfl

theorem tower_anti (K : Set X) : Antitone (tower K : Ordinal.{v} → Set X) :=
  fun _ _ h => monotone_transfiniteIterate step (toDual K) (fun _ => inter_subset_left) h

theorem tower_subset (K : Set X) (a : Ordinal.{v}) : tower K a ⊆ K := by
  simpa only [tower_zero] using tower_anti K (show 0 ≤ a from bot_le)

theorem tower_closed [T1Space X] {K : Set X} (hc : IsClosed K) (a : Ordinal.{v}) :
    IsClosed (tower K a) := by
  induction a using Ordinal.limitRecOn with
  | zero => simpa only [tower_zero] using hc
  | succ a ih =>
    rw [tower_next]
    exact ih.inter (isClosed_derivedSet _)
  | limit a ha ih =>
    rw [tower_limit _ ha]
    exact isClosed_iInter fun b => ih b.val b.property

theorem tower_succ [T1Space X] {K : Set X} (hc : IsClosed K) (a : Ordinal.{v}) :
    tower K (succ a) = derivedSet (tower K a) := by
  rw [tower_next]
  exact inter_eq_right.mpr ((isClosed_iff_derivedSet_subset _).mp (tower_closed hc a))

end ChainSpectra
