import CutOverlaps.HistoryScanLeft

/-! Passing from a cheap forward report and a universal lower
bound for row reports to a quantitative posterior estimate. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

variable (q : Pack A) [Fintype A] (p : Normal F K D I V i r)

instance law_probability (l : ℕ) : IsProbabilityMeasure (law q l) :=
  Clock.probability (records q) l

def Reverse (φ : A → ℂ → ℂ) (I : Set ℂ) (L : q.R → X) (l t : ℕ) (b : ℝ) : Prop :=
  ∀ R : Word q.R l → ℕ, Report q φ I R t →
    l * Dictionary.price q.ν L - b ≤ Dictionary.price (law q l) R

omit [Fintype A] in
theorem reverse_of_condition {L : q.R → X} {t : ℕ} {b : ℝ}
    (account : ∀ R : Word q.R l → ℕ, Report q φ I R t → FromRight q L R b) :
    Reverse q φ I L l t b :=
  fun _ report => Clock.right_cost (records q) (account _ report)

def Efficient (l t v : ℕ) (e : ℝ) : Prop :=
  ∃ R : Word q.R l → ℕ, Report q φ I R t ∧ Dictionary.price (law q l) R ≤ pointPrice q p v + e

def Reliable (l t v : ℕ) (d : ℝ) : Prop :=
  ∀ P, Forward q φ I P t → entropy q.paths univ (q.location p v) (listing q P l) ≤ d

theorem transfer {L : q.R → X} {t u v : ℕ} {b d g e : ℝ}
    (cheap : LowCost q φ I L t b)
    (pay : Reverse q φ I L l u g)
    (pred : Reliable q p l t v d)
    (discount : Efficient q p l u v e) :
    l * (FromLeft q p L v - 6) ≤ d + l*b + g + e := by
  obtain ⟨R,hR,he⟩ := discount
  obtain ⟨P,hP,hb⟩ := cheap
  have fw : entropy q.paths univ (q.location p v) (listing q L l) ≤ d + l*b := by
    refine (Shared.signal q.paths _ _ (listing q P l)).trans (add_le_add ?_ ?_)
    · exact (entropy_mono q.paths MeasurableSet.univ _ (snd _ _)).trans (pred P hP)
    exact (Clock.listing_conditional (records q) P L l).trans_le
      (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg l))
  have money := left_cost q p L v l
  rw [left_balance] at money
  linarith only [fw,money,pay R hR,he]


end CutOverlaps.History.Sets.Scan
