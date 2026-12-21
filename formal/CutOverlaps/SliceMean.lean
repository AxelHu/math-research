import CutOverlaps.SliceIteration

/-! Recover local mass times the block information, up to a
uniformly bounded overhead and a loss of five bits plus exterior
information per fixed block. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Chunk
open Cells

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A)

theorem local_mean (F : Cells (Path A)) (m : ℕ) (pos : 0 < m) {s : ℝ}
    (near : m*s - 1 ≤ entropyOf p (words A m) - entropy p.law univ (words A m) F) :
    ∃ K : ℝ, ∀ Z : Cells (Path A), ∀ k : ℕ,
      (∀ n < k*m, entropy p.law univ (Grid.moved F n) ((words A n).pair Z) ≤ 2) →
      ∀ B : Set (Path A), MeasurableSet B →
      p.law.real B * (k*(m*s)) ≤
        (∫ x in B, score p.law univ Z (trivialCells A) x ∂p.law)
          + k*(exteriorInfo p m+5) + K := by
  obtain ⟨K,all⟩ := Drift.event_lower (p.ergodic (b := (m:ℤ)) (by omega))
    (reward_measurable p (words A m) F) (reward_integrable p _ _) (reward_bounded p _ _)
  refine ⟨K+1,?_⟩
  intro Z k cheap B mB
  have step := localized_total p mB Z F m k pos cheap
  have low := all B mB k
  rw [reward_mean] at low
  have prob := measureReal_mono (μ := p.law) (subset_univ B)
  rw [probReal_univ] at prob
  have nk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  have est := mul_le_mul_of_nonneg_left near
    (mul_nonneg (measureReal_nonneg : 0 ≤ p.law.real B) nk)
  linarith only [est,step,low,mul_le_mul_of_nonneg_right prob nk]

end CutOverlaps.Chunk

namespace CutOverlaps.Phase.Presentation
open Components Angles Cells

variable {A 𝕜 K : Type*} [MeasurableSpace A] [RCLike 𝕜]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    (s : Presentation r.inner K) [CompactSpace I] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype K]
    (d : Distortion.Data g Z) (live : Z.Nonempty) (sub : Z ⊆ I) (p : Process A)

def surprise (L : ℕ) := score p.law univ (s.coding.cell 0 L) (trivialCells A)

include d live sub in
theorem local_block {a : ℝ} (above : s.lyapunov p < a) {m : ℕ} (pos : 0 < m) :
    ∃ C K : ℝ, ∀ k L : ℕ, (k*m:ℕ)*a + C ≤ L →
      ∀ B : Set (Path A), MeasurableSet B →
      p.law.real B * (k*(m*s.projectionEntropy p)) ≤
        (∫ x in B, s.surprise p L x ∂p.law) + k*(exteriorInfo p m+5) + K := by
  obtain ⟨R,near⟩ := s.witness s.on_core (injective_inner r) p m
  obtain ⟨C,all⟩ := s.decode_reading d live sub p above R
  obtain ⟨M,low⟩ := Chunk.local_mean p ((s.observed s.on_core).read R) m pos near
  have ha := (s.lyapunov_positive d live sub p).trans above
  refine ⟨C,M,?_⟩
  intro k L pay
  refine low _ k ?_
  intro n hn
  exact all n L ((add_le_add (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hn.le) ha.le) le_rfl).trans pay)

end CutOverlaps.Phase.Presentation
