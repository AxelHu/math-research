import CutOverlaps.ClockPacketLeft

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

variable {K : Set unitInterval} (q : Source K) {V E : Type}


def pointPrice (v : ℕ) := entropy q.paths univ (location q.model v) (blank _)

theorem forward_cost {F : q.A → ℕ} {L : q.A → V} {b d : ℝ} {l v : ℕ}
    (cost : entropy q.paths univ (symbol F) (symbol L) ≤ b)
    (h : entropy q.paths univ (location q.model v) (listing q F l) ≤ d) :
    entropy q.paths univ (location q.model v) (listing q L l) ≤ d + l * b := by
  refine (Shared.signal q.paths _ _ (listing q F l)).trans (add_le_add ?_ ?_)
  · exact (entropy_mono q.paths MeasurableSet.univ _ (snd _ _)).trans h
  rw [listing_conditional]
  exact mul_le_mul_of_nonneg_left cost (by positivity)

theorem left_balance (L : q.A → V) (l v : ℕ) :
    entropy q.paths univ (listing q L l) (location q.model v) =
      l * price q.ν L + entropy q.paths univ (location q.model v) (listing q L l) -
        pointPrice q v := by
  have h := balance q.paths univ (listing q L l) (blank _) (location q.model v)
  rw [pair_unit,pair_unit,listing_price] at h
  unfold pointPrice
  linarith only [h]

theorem estimate {L : q.A → V} {l t v : ℕ} {b d r e : ℝ}
    (cheap : LowCost q L t b)
    (predict : ∀ F, forward q F t →
      entropy q.paths univ (location q.model v) (listing q F l) ≤ d)
    {R : Word q.A l → E} (reverse : FromRight q L R r)
    (rough : price (row q l) R ≤ pointPrice q v + e) :
    l * (FromLeft q L v - three) ≤ d + l * b + r + e := by
  obtain ⟨F,hF,hb⟩ := cheap
  have fw := forward_cost q hb (predict F hF)
  have money := left_cost q L v l
  rw [left_balance] at money
  linarith only [fw,money,right_cost q reverse,rough]

def Efficient (l t v : ℕ) (e : ℝ) : Prop :=
  ∃ R : Word q.A l → ℕ, report q R t ∧ price (row q l) R ≤ pointPrice q v + e

def Reliable (l t v : ℕ) (d : ℝ) : Prop :=
  ∀ F, forward q F t → entropy q.paths univ (location q.model v) (listing q F l) ≤ d

theorem transfer {L : q.A → V} {l t u v : ℕ} {b d r e : ℝ}
    (cheap : LowCost q L t b)
    (pay : ∀ R : Word q.A l → ℕ, report q R u → FromRight q L R r)
    (predict : Reliable q l t v d)
    (discount : Efficient q l u v e) :
    l * (FromLeft q L v - three) ≤ d + l * b + r + e := by
  obtain ⟨R,hR,he⟩ := discount
  exact estimate q cheap predict (pay R hR) he

end DistinctPressure.PacketGain.Clock
