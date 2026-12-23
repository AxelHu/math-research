import CutOverlaps.PlaceSelectRiserRows

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Riser
open Shield Cells Dictionary DistinctPressure DistinctPressure.PacketGain Port

variable {s j t h b E N J M : ℕ} [NeZero s] [NeZero j] (k : Kit A s j t h)
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {B₀ V₀ C L G H R P T c : ℕ} {ε ζ θ β δ a : ℝ}
local notation "run" => RealMultipliers.word φ

variable {L₁ : Bool → List A} {L₂ : ℕ → Bool → List A} {F₀ : ℕ}

theorem width (p : Lens.Precision D (ε/10) θ) (atlas : Locate.Atlas I V)
    (pos : 0 < ε) (small : ε < 1/2) (wide : (dimH K).toReal < θ)
    (pv : 0 < V₀) (pz : 0 < ζ) (tiny : ζ < 1/20)
    (gates : Oriented.Gates d δ p.η L₁ L₂ G F₀)
    (outer : Split.Exterior d (R+4) C) (B₀ : ℕ) :
    ∃ L : ℕ, 0 < L ∧
      (∀ b : ℕ, ∀ᶠ n in atTop, TestGate d p C L G F₀ b R n ζ) ∧
      (∀ E : ℕ, ∀ᶠ n in atTop, Mid.Timing d atlas p (2*d.data.maximum) (Fintype.card A)
        5 (E+5) L (6*G+1) V₀ n) ∧
      ∀ a : ℝ, 0 ≤ a → a ≤ (dimH K).toReal →
        ((dimH K).toReal-a)*(B₀+6*G*L:ℕ) ≤ ε →
        ∀ j : ℕ, 0 < j → ∀ᶠ n in atTop, ∀ (s : ℕ) [NeZero s] [NeZero j] (t h : ℕ)
          (k : Kit A s j t h), k.L = L₁ → k.T = L₂ → Inputs k d p a δ B₀ C L G F₀ R n := by
  letI : Nonempty A := ⟨i⟩
  have big : 0 < 6*G := Nat.mul_pos (by decide) gates.positive
  have goes : Tendsto (fun L => 6*G*L) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n big) tendsto_id
  have look := Watch.detects d p (M := Fintype.card A) Fintype.card_pos pos small
    (half_pos d.base.gap.1) (10*G)
  have rates := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((Fintype.card A:ℝ)/(p.κ/2)))
  obtain ⟨L,det,more,space,cap⟩ := ((goes.eventually look).and ((goes.eventually
    (gates.large C)).and ((Split.room C ENNReal.toReal_nonneg wide p.beta).and rates))).exists
  have limit : L ≤ B₀+6*G*L := (Nat.le_mul_of_pos_left L big).trans (Nat.le_add_left _ _)
  refine ⟨L,space.positive,?_,?_,?_⟩
  · intro b
    filter_upwards [det (span b R) (16*C) (20*G) L F₀ ζ pz tiny] with n ok
    intro X _ _ μ u q W l S contract uniform macro₀
    exact ok S contract uniform.power uniform.base macro₀
  · intro E
    exact Mid.timing d atlas p (by linarith only [d.data.large]) space.positive pv
      ((div_le_iff₀' (half_pos p.room)).mp cap) _ _ _
  intro a pa le paid j pj
  have ok := Split.uniform d.base.cap outer space limit pa le (paid.trans (by linarith))
  filter_upwards [ok,more j pj] with n test m
  intro s _ _ t h k l r
  refine ⟨?_,?_⟩
  · intro q batch
    rw [Nat.cast_mul] at batch
    exact test batch
  intro q cut gain
  rw [l,r] at cut
  exact m q cut gain

end Riser

end CutOverlaps.History.Sets
