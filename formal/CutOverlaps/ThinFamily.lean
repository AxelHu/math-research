import CutOverlaps.TargetResidual
import CutOverlaps.DiscTrial
import CutOverlaps.AvoidScale

/-! Uniform avoidance. The exponents are fixed before N, the targets
and the final word length. They also work for arbitrarily long words. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Avoid
open Components

universe v
variable {A X : Type*} [MetricSpace X] [Nonempty A] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {f : A → Action X} {D : ℕ} {d η : ℝ}

def Scale (p : Process A) (f : A → Action X) (d η : ℝ) (C R : ℕ) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ (J : Type v) [Fintype J], (Fintype.card J:ℝ) ≤ d^N →
    ∀ E : J → Set X, (∀ j, Thin (E j) (4*tolerance ((C*N:ℕ):ℝ))) →
      ∀ m : ℕ, R*N ≤ m → p.law.real (⋂ j, outside f m (E j))ᶜ ≤ η

theorem scale_of_separated (p : Process A) (hp : p.Positive) (lower : Lower f D)
    {a : ℕ} {δ : ℝ} (gap : Separated f a δ) (hd : 0 ≤ d)
    (pos : 0 < η) (small : η ≤ 1) :
    ∃ L : ℕ, 0 < L ∧ ∀ B : ℕ, 4*tolerance B ≤ δ →
      Scale.{v} p f d η (exponent D a L B) (2*a*L) := by
  obtain ⟨L,positive,all⟩ := many_targets.{v} p hp a hd pos small
  refine ⟨L,positive,?_⟩
  intro B tiny N hn J _ size E thin m long
  refine all N hn J size (fun j => outside f m (E j)) ?_
  intro j i hi u
  have room : a*i+a ≤ m := calc
    a*i+a = a*(i+1) := (Nat.mul_succ _ _).symm
    _ ≤ a*(2*(L*N)) := Nat.mul_le_mul_left _ hi
    _ = 2*a*L*N := by ring
    _ ≤ m := long
  exact trial lower gap (thin j) room (radius_cost tiny hn hi) u

variable [CompactSpace X]

theorem scale (p : Process A) (hp : p.Positive) (x₀ : X)
    (shrink : Shrinking f) (moves : Moving f) (lower : Lower f D)
    (hd : 0 ≤ d) (pos : 0 < η) (small : η ≤ 1) :
    ∃ C R : ℕ, 0 < C ∧ 0 < R ∧ Scale.{v} p f d η C R := by
  obtain ⟨a,ha,δ,hdist,gap⟩ := separated shrink x₀ moves
  obtain ⟨L,hL,choice⟩ := scale_of_separated.{v} p hp lower gap hd pos small
  obtain ⟨B,hB,tiny⟩ := residual_scale hdist
  exact ⟨_,_,by unfold exponent; positivity,by positivity,choice B tiny⟩

end CutOverlaps.Avoid
