import EntropyIncrements.Countable.Channel
import EntropyIncrements.Countable.Uniform

/-!
# Smooth limits for partial sums of countable product inputs

Use the same boxes for every partial sum. The one-dimensional signal in
the product alphabet only records the block under consideration, while
the finite laws on configurations still retain all coordinates.
-/

noncomputable section
open Finset Filter Real
open scoped Topology

namespace EntropyIncrements.Gauss

theorem countable_labels {α : Type*} {p : α → ℝ} (hp : ∀ i, 0 < p i)
    (hs : HasSum p 1) : Countable α := by
  have h := hs.summable.countable_support
  rwa [Function.support_eq_univ (fun i => (hp i).ne'), Set.countable_univ_iff] at h

theorem mass_exhaustion {α : Type*} {p : α → ℝ} (hp : ∀ i, 0 < p i)
    (hs : HasSum p 1) : ∃ s : ℕ → Finset α, (∀ n, (s n).Nonempty) ∧
      Monotone s ∧ ∀ i, ∃ n, i ∈ s n := by
  classical
  letI : Countable α := countable_labels hp hs
  haveI : Nonempty α := by
    by_contra! hem
    exact one_ne_zero (hs.unique hasSum_empty)
  obtain ⟨f, hf⟩ := exists_surjective_nat α
  refine ⟨fun n => (range (n+1)).image f, ?_, ?_, ?_⟩
  · exact fun n => ⟨f 0, mem_image.mpr ⟨0, mem_range.mpr (Nat.zero_lt_succ n), rfl⟩⟩
  · exact fun _ _ h => image_subset_image (range_mono (Nat.succ_le_succ h))
  · intro i
    obtain ⟨n, hn⟩ := hf i
    exact ⟨n, mem_image.mpr ⟨n, mem_range.mpr (Nat.lt_succ_self n), hn⟩⟩

theorem curve_reindex {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (p Y : β → ℝ) :
    curve p Y = curve (fun i => p (e i)) (fun i => Y (e i)) := by
  have hm (t x : ℝ) : mix p Y t x =
      mix (fun i => p (e i)) (fun i => Y (e i)) t x :=
    (e.sum_comp (fun i => p i * bell (x - exp t * Y i))).symm
  funext t
  unfold curve
  rw [← e.sum_comp]
  simp only [hm]

variable {I : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*}

abbrev cutLaw (w : ∀ i, Ω i → ℝ) (s : ∀ i, ℕ → Finset (Ω i)) (n : ℕ) :=
  weight (fun i => cutWeight (w i) (s i n))

abbrev cutBlock (X : ∀ i, Ω i → ℝ) (s : ∀ i, ℕ → Finset (Ω i)) (n : ℕ)
    (t : Finset I) := blockSum (fun i (x : ↥(s i n)) => X i x.1) t

theorem box_curve (w X : ∀ i, Ω i → ℝ) (s : ∀ i, ℕ → Finset (Ω i))
    (n : ℕ) (t : Finset I) :
    curve (cutWeight (weight w) (box s n)) (fun a => blockSum X t a.1) =
      curve (cutLaw w s n) (cutBlock X s n t) := by
  rw [curve_reindex (boxEquiv s n)]
  change curve (fun a => weight w (boxEquiv s n a).1 / (∑ b ∈ box s n, weight w b))
    (fun a => blockSum X t (boxEquiv s n a).1) = _
  simp only [box_cutWeight]
  rfl

variable {w : ∀ i, Ω i → ℝ} {s : ∀ i, ℕ → Finset (Ω i)}
    (hw : ∀ i x, 0 < w i x) (hs : ∀ i, HasSum (w i) 1)
    (he : ∀ i, Summable (fun x => w i x * (-log (w i x))))
    (hne : ∀ i n, (s i n).Nonempty) (hmono : ∀ i, Monotone (s i))
    (hcov : ∀ i x, ∃ n, x ∈ s i n)

include hw hs he hne hmono hcov

theorem uniform_block_curve (X : ∀ i, Ω i → ℝ) (t : Finset I) :
    TendstoUniformly (fun n => curve (cutLaw w s n) (cutBlock X s n t))
      (countableCurve (weight w) (blockSum X t)) atTop := by
  simpa only [box_curve] using tendstoUniformly_countableCurve (weight w) (blockSum X t)
    (weight_pos hw) (weight_hasSum hw hs) (weight_entropy_summable hw hs he) (box s)
    (box_nonempty hne) (box_mono hmono) (box_cover hmono hcov)

theorem block_profile_limit (X : ∀ i, Ω i → ℝ) (t : Finset I) :
    ∃ P : Profile (countableEntropy (weight w) (blockSum X t)),
      P.F = countableCurve (weight w) (blockSum X t) ∧ ContDiff ℝ 1 P.M ∧
      ∀ r, Tendsto (fun n => fisher (cutLaw w s n) (cutBlock X s n t) r)
        atTop (𝓝 (P.M r)) := by
  refine smooth_channel_limit (cutLaw w s) (fun n => cutBlock X s n t)
    (fun n => weight_pos (fun i => cutWeight_pos (hw i) (s i n)))
    (fun n => weight_sum (fun i => cutWeight_sum (hw i) (hne i n)))
    (uniform_block_curve hw hs he hne hmono hcov X t) ?_
  have e (n : ℕ) : discreteEntropy (cutLaw w s n) (cutBlock X s n t) =
      entropy (cutLaw w s n) (cutBlock X s n t) :=
    discreteEntropy_eq_entropy _ (fun _ _ => Iff.rfl)
  simp_rw [← e]
  exact cutWeight_discreteEntropy_tendsto hw hs he hmono hcov X t

end EntropyIncrements.Gauss
