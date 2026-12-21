import CutOverlaps.ProjectedTotal
import CutOverlaps.NaturalMean
import CutOverlaps.PrefixMarkers

/-! The exact mean symbolic clock supplies the leading coefficient,
without an ergodic time approximation. Only the k endpoints per row
and the side entropy remain. -/

noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer Packet Lags

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) {s : A → RatioMark K} (r : ClockRange s) (c : A → Space K)
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {p : Process A} (hp : p.Positive)


include r in
omit [Nonempty A] in
theorem time_mean (p : Process A) (L : ℕ) :
    Integrable (fun x => time (RatioMark.timeOf s) x L) p.law ∧
      (∫ x, time (RatioMark.timeOf s) x L ∂p.law) = L*Natural.chi p s := by
  let f (x : Path A) := RatioMark.timeOf s (x 0)
  have live : ∀ x, 0 ≤ f x := fun x => r.positive.le.trans (r.lower (x 0))
  have mf : Measurable f := (measurable_of_countable (RatioMark.timeOf s)).comp (measurable_pi_apply 0)
  have it : Integrable f p.law :=
    Integrable.of_bound mf.aestronglyMeasurable r.hi
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (live x)]; exact r.upper (x 0))
  have pres (i : ℕ) : MeasurePreserving (shift i) p.law p.law :=
    ⟨measurable_shift _,p.stationary _⟩
  have jt (i : ℕ) (_ : i ∈ range L) : Integrable (fun x => f (shift i x)) p.law :=
    (pres i).integrable_comp_of_integrable it
  have e : (fun x => time (RatioMark.timeOf s) x L) =
      (fun x => ∑ i ∈ range L, f (shift i x)) := by
    simp [time,f,MobiusOverlaps.Cuts.shift]
  rw [e,integral_finset_sum _ jt]
  refine ⟨integrable_finset_sum _ jt,?_⟩
  have q (i : ℕ) : (∫ x, f (shift i x) ∂p.law) = Natural.chi p s :=
    by
      rw [←integral_map (pres i).measurable.aemeasurable mf.aestronglyMeasurable, (pres i).map_eq]
      rfl
  simp only [q,sum_const,card_range,nsmul_eq_mul]

include r in
theorem true_starts (k : ℕ) :
    N*Natural.chi p s ≤ a.validStarts s c (a.laws hp) k (a.joint hp) + m*k := by
  let q := a.laws hp
  let P := a.joint hp
  let f x := (a.tickAt s c q m x:ℝ)
  have v : (∫ x, f x ∂P) ≤ a.validStarts s c q k P + m*k := by
    have h := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite
      (a.count_lower s c q k)
    rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const,probReal_univ,
      one_smul] at h
    exact h
  refine le_trans ?_ v
  rw [←Kernel.transfer (a.source hp) f,←(time_mean r p N).2]
  refine integral_mono (time_mean r p N).1
    ((a.source hp).integrable_comp_of_integrable (show Integrable f P from Integrable.of_finite)) ?_
  intro x
  change _ ≤ ((before ((a.frames s c).marks _ (a.read hp x)) m).level:ℝ)
  rw [a.formed s c hp m le_rfl,a.last,RatioMark.level,RatioMark.cost_word]
  exact Nat.le_ceil _

variable (s) in
theorem side_total {η : ℝ} (marks : ∀ i ≥ n, entropyOf p (productLabel s i) ≤ η*i) :
    a.sideEntropy s c (a.laws hp) (a.joint hp) ≤ η*N := by
  refine (sum_le_sum (s := univ) (g := fun j => η*(a.len j))
    (f := fun j => price (a.joint hp) (a.factor hp s c j))
    (fun j _ => (a.price_factor hp s c j).trans_le (marks _ (a.short j)))).trans ?_
  rw [←mul_sum,←Nat.cast_sum,a.total]

theorem endpoint_price (p : Process A) (s : A → RatioMark K) (L : ℕ) :
    Natural.conditioned s c p L ≤ Natural.charge s c p L := by
  rw [Natural.charge,←Natural.scalar_entropy]
  exact Cells.entropy_mono p.law MeasurableSet.univ _ (by
    intro x; rw [Cells.blank_at]; exact Set.subset_univ _)

end CutOverlaps.Dictionary.Layout
