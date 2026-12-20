import AtomicProfiles.WordEnergy
import AtomicProfiles.Average

/-! The concrete invariant law at one dyadic scale. -/

noncomputable section
namespace AtomicProfiles
open Finset MeasureTheory SpectralThresholds ProbabilityTheory Function
open scoped Classical

def wordSet (b n k : ℕ) := ((range n).powersetCard k).image (wordPoint b n)

def wordLaw (b n k : ℕ) := uniformOn (wordSet b n k : Set Torus)

variable {b n k : ℕ}

lemma wordSet_size (hb : 2 ≤ b) (hk : k < n) :
    (wordSet b n k).card = n.choose k := by
  rw [wordSet, card_image_of_injOn (wordPoint_injective hb hk),
    card_powersetCard, card_range]

lemma wordLaw_probability (hb : 2 ≤ b) (hk : k < n) :
    IsProbabilityMeasure (wordLaw b n k) := by
  apply isProbabilityMeasure_uniformOn (wordSet b n k).finite_toSet
  apply Finset.card_pos.mp
  rw [wordSet_size hb hk]
  exact Nat.choose_pos hk.le

lemma wordSet_periodic (hb : 2 ≤ b) (hk : k < n) {x : Torus}
    (hx : x ∈ wordSet b n k) : IsPeriodicPt (times b) n x := by
  obtain ⟨s, _, rfl⟩ := mem_image.mp hx
  exact wordPoint_periodic hb (by omega) _

lemma wordLaw_periodic (hb : 2 ≤ b) (hk : k < n) :
    ∀ᵐ x ∂wordLaw b n k, IsPeriodicPt (times b) n x := by
  have hs : (wordSet b n k : Set Torus) ∈ ae (wordLaw b n k) := by
    rw [wordLaw, mem_ae_iff, uniformOn_eq_zero_iff (wordSet b n k).finite_toSet,
      Set.inter_compl_self]
  filter_upwards [hs] with x hx
  exact wordSet_periodic hb hk hx

lemma wordLaw_invariant (hb : 2 ≤ b) (hk : k < n) :
    MeasurePreserving (times b) (wordLaw b n k) (wordLaw b n k) := by
  have ht : Measurable (times b) := (continuous_nsmul b).measurable
  apply uniform_preserving (wordSet b n k).finite_toSet ht
  · intro x hx y hy he
    have he' := congrArg ((times b)^[n-1]) he
    change (times b)^[n-1] (times b x) = (times b)^[n-1] (times b y) at he'
    rw [← iterate_succ_apply, ← iterate_succ_apply, show (n-1).succ = n by omega,
      show (times b)^[n] x = x from wordSet_periodic hb hk hx,
      show (times b)^[n] y = y from wordSet_periodic hb hk hy] at he'
    exact he'
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
    rw [wordPoint_shift hb (by omega) (mem_powersetCard.mp hs).1]
    exact mem_image_of_mem _ (rotate_word hs)

theorem wordLaw_energy (hb : 2 ≤ b) (hk : k < n) (hp : 0 < k) :
    (∫ x, ‖first x - 1‖^2 ∂wordLaw b n k) ≤ wordConstant b * k / n := by
  rw [wordLaw, uniform_mean, wordSet_size hb hk, wordSet, sum_image (wordPoint_injective hb hk)]
  have hc := Nat.choose_pos hk.le
  apply (mul_le_mul_of_nonneg_left (word_energy_sum hb (by omega) hp)
    (by positivity : 0 ≤ (n.choose k:ℝ)⁻¹)).trans
  rw [inv_mul_cancel_left₀ (by positivity)]

end AtomicProfiles
