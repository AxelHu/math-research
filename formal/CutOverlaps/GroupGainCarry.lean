import CutOverlaps.GroupGainPair

/-! Replacing a grid sum by a sum of grid readings costs at most
log₂ n bits in the direction needed at the end. For a difference of
two coupled readings, a single carry suffices. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace CutOverlaps.GroupGain
open Dictionary Cells Phase

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
  (μ : Measure X) [IsProbabilityMeasure μ]

def loss (n : ℕ) := bits (1 / (n:ℝ))

theorem short_interval {n : ℕ} (hn : 0 < n) {f g : X → ℤ}
    (h : ∀ x, f x ≤ g x ∧ g x < f x + n) :
    cost μ f ≤ cost μ g + loss n := by
  have list : Lists (label f) (label g) n := by
    intro x
    let readings (i : Fin n) := {z | f z = g x - i.val}
    refine ⟨Finset.univ.image readings,Finset.card_image_le.trans (by simp),?_⟩
    intro y hy
    obtain ⟨lo,hi⟩ := h y
    have same : g y = g x := hy
    let a : Fin n := ⟨(g y - f y).toNat,by omega⟩
    have eq : g x - (a.val:ℤ) = f y := by simp only [a]; omega
    refine Finset.mem_image.mpr ⟨a,Finset.mem_univ _,?_⟩
    unfold readings
    rw [eq]
    rfl
  have e := list.price μ hn MeasurableSet.univ
  rw [probReal_univ,one_mul] at e
  exact (Shared.joint μ (label f) (label g)).trans (add_le_add le_rfl e)

theorem bin_difference (L : ℕ) (a b : ℝ) :
    bin L (a-b) ≤ bin L a - bin L b ∧ bin L a - bin L b < bin L (a-b) + 2 := by
  unfold bin
  rw [sub_div]
  constructor
  · have h : ⌊a / period L - b / period L⌋ < ⌊a / period L⌋ - ⌊b / period L⌋ + 1 :=
      Int.floor_lt.mpr (by
        push_cast
        linarith only [Int.lt_floor_add_one (a / period L),Int.floor_le (b / period L)])
    omega
  · have h : ⌊a / period L⌋ - ⌊b / period L⌋ - 1 ≤ ⌊a / period L - b / period L⌋ :=
      Int.le_floor.mpr (by
        push_cast
        linarith only [Int.floor_le (a / period L), Int.lt_floor_add_one (b / period L)])
    omega

theorem carry_difference (L : ℕ) (u : X → ℤ) (a b : X → ℝ) :
    cost μ (fun z => u z + bin L (a z - b z)) ≤
      cost μ (fun z => u z + (bin L (a z) - bin L (b z))) + 1 := by
  have l : loss 2 = 1 := by
    rw [loss,bits,one_div,Real.log_inv,neg_neg,Nat.cast_ofNat,div_self log_two_pos.ne']
  rw [←l]
  apply short_interval μ (by decide : 0 < 2)
  intro z
  have h := bin_difference L (a z) (b z)
  dsimp
  omega

theorem bin_sum {n : ℕ} (hn : 0 < n) (L : ℕ) (f : Fin n → ℝ) :
    ∑ i, bin L (f i) ≤ bin L (∑ i, f i) ∧ bin L (∑ i, f i) < (∑ i, bin L (f i)) + n := by
  unfold bin
  rw [Finset.sum_div]
  constructor
  · apply Int.le_floor.mpr
    rw [Int.cast_sum]
    exact Finset.sum_le_sum fun _ _ => Int.floor_le _
  · apply Int.floor_lt.mpr
    push_cast
    haveI : NeZero n := ⟨hn.ne'⟩
    have h := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
      (fun i _ => Int.lt_floor_add_one (f i / period L))
    simpa [Finset.sum_add_distrib] using h

theorem carry_sum {n : ℕ} (hn : 0 < n) (L : ℕ) (f : X → Fin n → ℝ) :
    cost μ (fun z => ∑ i, bin L (f z i)) ≤ H μ L (fun z => ∑ i, f z i) + loss n :=
  short_interval μ hn (fun z => bin_sum hn L (f z))

end CutOverlaps.GroupGain
