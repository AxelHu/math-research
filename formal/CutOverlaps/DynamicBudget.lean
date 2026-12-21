import CutOverlaps.DynamicProfit

/-! The undiscounted bill has a law of large numbers. Its mean
includes the genuine block entropy, not the sum of single-letter
entropies. The overhead may depend on the two tiers and the
target error, provided it is fixed before choosing a length. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical Function
namespace CutOverlaps.Dictionary.Past.Dynamic
open Finset
open Components Transfer Cells Topology
variable {A ι : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {a j : ℕ}

def basePrice (H : ℝ) (w : Word A a) := bits (wordProb p w) + H
def price (H : ℝ) (b : ι → Word A a → ℝ) (v : ι) (w : Word A a) :=
  basePrice p H w - b v w

omit [MeasurableSingletonClass A] [Fintype A] in
theorem base_nonneg {H : ℝ} (nn : 0 ≤ H) (w : Word A a) :
    0 ≤ basePrice p H w :=
  add_nonneg (bits_nonneg measureReal_nonneg
    ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)) nn

omit [MeasurableSingletonClass A] [Fintype A] in
theorem net_bill (H : ℝ) (b : ι → Word A a → ℝ) (u : Policy A ι a) (m : ℕ) (x : Path A) :
    bill (price p H b) u m x = Past.bill (a := a) (basePrice p H) m x - bill b u m x := by
  unfold bill price Past.bill
  rw [sum_sub_distrib]

variable [Nonempty A]

theorem base_rate (H : ℝ) :
    Tendsto (fun a : ℕ => averagePrice (a := a) (basePrice p H) p / a)
      atTop (𝓝 (Information.sourceRate p)) := by
  have wordsRate : Tendsto (fun a : ℕ => (∫ x, information p a x ∂p.law) / a)
      atTop (𝓝 (Information.sourceRate p)) := by
    refine (Information.ordinary_rate p).congr fun a => ?_
    rw [←Natural.normal p (words A a) a,←integral_div]
    simp only [word_score]
  have tiny : Tendsto (fun a : ℕ => H/(a:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := wordsRate.add tiny
  rw [add_zero] at h
  apply h.congr
  intro n
  have it := (information_depends p n).integrable p.law
  rw [averagePrice,←word_mean]
  change _ = (∫ x, information p n x + H ∂p.law) / n
  rw [integral_add it (integrable_const _),integral_const,probReal_univ,one_smul,add_div]

variable {K : Type*} [Fintype K] {s : A → RatioMark K} (r : ClockRange s)

include r in
theorem time_budget {t ζ : ℝ} (pt : 0 < t) (room : t * Natural.chi p s < ζ) (H : ℝ) :
    ∀ᶠ a : ℕ in atTop, 0 < a ∧ ∃ L : ℕ, 0 < L ∧ a * Natural.chi p s < L ∧
      t*L - ζ*a + averagePrice (a := a) (basePrice p H) p < a * Information.sourceRate p := by
  have chi := positive_clock p r
  have e : Natural.chi p s < ζ/t := (lt_div_iff₀ pt).mpr (by rwa [mul_comm])
  obtain ⟨l,fast,slack⟩ := exists_between e
  have g : t*l < ζ := by rw [mul_comm]; exact (lt_div_iff₀ pt).mp slack
  have L := depth_rate (chi.trans fast)
  have F := (L.const_mul t).add (base_rate p H)
  have h := F.eventually_lt_const (show t*l + Information.sourceRate p <
      Information.sourceRate p + ζ by linarith only [g])
  filter_upwards [L.eventually_const_lt fast,h,eventually_gt_atTop 0] with n hl hc hn
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have gt : (n:ℝ)*Natural.chi p s < depthAt l n := by
    rw [mul_comm]
    exact (lt_div_iff₀ pn).mp hl
  refine ⟨hn,depthAt l n,Nat.cast_pos.mp ((mul_pos pn chi).trans gt),gt,?_⟩
  change t * ((depthAt l n:ℝ) / n) + averagePrice (a := n) (basePrice p H) p / n < _ at hc
  rw [←mul_div_assoc,←add_div,div_lt_iff₀ pn] at hc
  linarith only [hc]

end CutOverlaps.Dictionary.Past.Dynamic
