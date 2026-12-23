import CutOverlaps.HistoryDiskReport

/-! Removing the common inner suffix gives an exponentially
accurate report relative to the outer scale. Only one of the two
word lengths is needed in the denominator estimate. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Disks
open Distortion Phase
variable {f g : ℂ → ℂ} {a b c z u : ℂ} {R r M m L t ε : ℝ} {k n : ℕ}

open Sets RealMultipliers Components MobiusOverlaps.Cuts
variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ}
  {Ω K I V : Set ℂ} {q : ℂ} {D : ℝ} {F : OpenFamily Ω φ} {i : A} {w : List A}

namespace Ground
variable (p : Ground F K D I V i q)
include p

open Angles

def Close (φ : A → ℂ → ℂ) (I : Set ℂ) (w v : List A) (e : ℝ) : Prop :=
  ∀ x ∈ I, dist (RealMultipliers.word φ w x) (RealMultipliers.word φ v x) ≤ e

theorem read_suffix (H : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, 0 < n → ∀ w v S : List A, (v ++ S).length ≤ H*n →
      ∀ E : ℕ, Close φ I (w ++ S) (v ++ S) (period ((E+p.P*H)*n)) →
      Bound (errorMap φ w v) (RealMultipliers.word φ S 0) (period (B*n)) (period (E*n)) := by
  obtain ⟨B,inside⟩ := p.image_rate H
  refine ⟨B,?_⟩
  intro n pos w v S len E small
  rw [List.length_append] at len
  have hit := ball_subset_closedBall.trans (inside n pos S (by omega))
  have sub : ball (RealMultipliers.word φ S 0) (period (B*n)) ⊆ V :=
    hit.trans (((p.stays S).image_subset).trans p.base.sys.sub)
  refine ⟨period_pos _,(p.error_regular w v).differentiableOn.mono sub,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := hit hz
  rw [errorMap,read_diff (p.size_pos w v)]
  have he := small x hx
  rw [word_append,word_append,Function.comp_apply,Function.comp_apply,Nat.add_mul,
    period_add,Nat.mul_assoc] at he
  have low : period (p.P*(H*n)) ≤ pairSize φ w v :=
    (Jet.anti (Nat.mul_le_mul_left _ (show v.length ≤ H*n by omega))).trans
      ((p.slope v p.center).1.trans (le_max_right _ _))
  exact he.trans (mul_le_mul_of_nonneg_left low (period_pos _).le)

theorem amplify (H : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, 0 < n → ∀ w v S : List A, (v ++ S).length ≤ H*n →
      ∀ E : ℕ, Close φ I (w ++ S) (v ++ S) (period ((E+p.P*H)*n)) →
      Bound (errorMap φ w v) (RealMultipliers.word φ S 0) (period (B*n)) (period (E*n)) ∧
      Bound (errorMap φ w v) (RealMultipliers.word φ S 0) p.h (1 + 4*p.data.maximum^2*p.C) := by
  obtain ⟨B,test⟩ := p.read_suffix H
  refine ⟨B,?_⟩
  intro n pos w v S len E small
  have h := test n pos w v S len E small
  have ha := p.stays S p.origin
  have sub := ball_subset_closedBall.trans (p.margin _ ha)
  exact ⟨h,p.pos,(p.error_regular w v).differentiableOn.mono sub,
    fun _ hz => p.amplitude w v (p.base.sys.sub ha) (sub hz) (h.center.trans (Jet.unit _))⟩


end Ground

end CutOverlaps.History.Disks
