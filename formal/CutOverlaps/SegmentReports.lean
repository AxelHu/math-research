import CutOverlaps.SegmentPropagation

/-! Ordinary exponential reports can use the supremum
distance on the original real interval. There is one fixed
loss of precision in the lift, independent of the word length,
the report, the law, and the requested exponent. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Lift
open Components Phase

variable {A : Type*} {f : A → ℝ → ℝ} {g : A → ℂ → ℂ}
    {I : Set ℝ} {J : Set ℂ}

theorem contrast_bound {U V : Set ℂ} (sys : RegularSystem g U V) {m : ℕ}
    (price : Metric.diam V ≤ (2:ℝ)^m) (n : ℕ) (w v : Path A) :
    Zeros.Bounded V (fun z => composeMaps g n w z - composeMaps g n v z) ((2:ℝ)^m) := by
  refine ⟨by positivity,?_,?_⟩
  · exact fun _ h => ((sys.word_diff n w h).sub (sys.word_diff n v h)).differentiableWithinAt
  intro z hz
  rw [←dist_eq_norm]
  exact (Metric.dist_le_diam_of_mem sys.compact.isBounded
    (sys.stays n w hz) (sys.stays n v hz)).trans price

variable [MeasurableSpace A] {r : Realized f I Unit} {q : Realized g J Unit}

def IntervalAccurate (f : A → ℝ → ℝ) (I : Set ℝ)
    (n : ℕ) (P : Cells (Path A)) (δ : ℝ) :=
  ∀ w v, w ∈ P.atPoint v → ∀ x ∈ I, dist (composeMaps f n w x) (composeMaps f n v x) ≤ δ

def IntervalReports (f : A → ℝ → ℝ) (I : Set ℝ) (p : Process A) (S : ℝ) : Prop :=
  ∀ L : ℕ, 0 < L → ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∃ P : Cells (Path A),
      IntervalAccurate f I n P (period (L*n)) ∧ entropyOf p P ≤ (S+err n) * (n:ℝ)

namespace Aligned

variable (h : Aligned r q)
include h

theorem lift_accuracy :
    ∃ K : ℕ, 0 < K ∧ ∀ m : ℕ, 0 < m → ∀ n : ℕ, ∀ P : Cells (Path A),
      IntervalAccurate f I n P (period (K*m)) → Accurate q.system.inner n P (period m) := by
  obtain ⟨b,price⟩ := Segment.to_dyadic (Metric.diam q.outer)
  have compact := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace q.core)
  obtain ⟨K,hK,propagate⟩ :=
    Segment.propagate compact h.connected q.system.inside h.nontrivial h.inside b
  refine ⟨K,hK,?_⟩
  intro m hm n P acc w v same
  rw [q.system.close _ _ _ (period_pos _).le]
  have bound := contrast_bound q.system price n w v
  have small (t : ℝ) (ht : t ∈ I) :
      ‖composeMaps g n w t - composeMaps g n v t‖ ≤ period (K*m) := by
    rw [←dist_eq_norm,h.trace.words h.forward _ _ ht,h.trace.words h.forward _ _ ht,
      Complex.isometry_ofReal.dist_eq]
    exact acc w v same t ht
  intro z hz
  rw [dist_eq_norm]
  exact propagate m hm _ bound small z hz

theorem restrict_accuracy {P : Cells (Path A)} {n : ℕ} {δ : ℝ} (nn : 0 ≤ δ)
    (acc : Accurate q.system.inner n P δ) : IntervalAccurate f I n P δ := by
  intro w v same x hx
  have close := (q.system.close _ _ _ nn).mp (acc w v same) _ (h.mem hx)
  rwa [h.trace.words h.forward _ _ hx,h.trace.words h.forward _ _ hx,
    Complex.isometry_ofReal.dist_eq] at close

theorem ordinary (p : Process A) (S : ℝ) :
    OrdinaryReports q.system.inner p S ↔ IntervalReports f I p S := by
  constructor
  · intro reports L pos
    obtain ⟨err,limit,all⟩ := reports L pos
    refine ⟨err,limit,?_⟩
    filter_upwards [all] with n hn
    obtain ⟨P,acc,cost⟩ := hn
    exact ⟨P,h.restrict_accuracy (period_pos _).le acc,cost⟩
  intro reports L pos
  obtain ⟨K,hK,transfer⟩ := h.lift_accuracy
  obtain ⟨err,limit,all⟩ := reports (K*L) (Nat.mul_pos hK pos)
  refine ⟨err,limit,?_⟩
  filter_upwards [all,eventually_gt_atTop 0] with n hn positive
  obtain ⟨P,acc,cost⟩ := hn
  rw [Nat.mul_assoc] at acc
  exact ⟨P,transfer _ (Nat.mul_pos pos positive) n P acc,cost⟩

end Aligned
end CutOverlaps.Lift
