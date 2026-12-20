import HolomorphicSpectra.Contact

/-!
# A strict gap forces a missing middle contact

At the observed parameter the best uncapped score must come
from above the cap. For a large price the cheapest point wins
against every point above the cap. Comparing the two support
functions yields a crossing with contacts on both sides.
-/

noncomputable section
namespace HolomorphicSpectra
open Set

def low (A : Set Point) (d : ℝ) : Set Point :=
  A ∩ {x : Point | x.1 ≤ d}

def high (A : Set Point) (d : ℝ) : Set Point :=
  A ∩ {x : Point | d ≤ x.1}

variable {A : Set Point} {c d u s : ℝ}

theorem compact_low (h : IsCompact A) (d : ℝ) : IsCompact (low A d) :=
  h.inter_right (isClosed_le continuous_fst continuous_const)

theorem compact_high (h : IsCompact A) (d : ℝ) : IsCompact (high A d) :=
  h.inter_right (isClosed_le continuous_const continuous_fst)

namespace Strict

theorem high_wins (gap : Strict A d c) (h : IsCompact A) (ne : A.Nonempty) :
    (high A d).Nonempty ∧ ((low A d).Nonempty →
      pressure (low A d) c < pressure (high A d) c) := by
  have hgap := lt_of_lt_of_le gap (stationary_le_pressure h ne d c)
  obtain ⟨y, hy, ey, _⟩ := pressure_attained h ne c
  have hd : d < y.1 := by
    by_contra! he
    have hh := le_spatial h hy d c
    rw [ey] at hgap
    unfold capped at hh
    rw [min_eq_right he] at hh
    exact (not_lt_of_ge hh) hgap
  have hm : y ∈ high A d := ⟨hy, hd.le⟩
  refine ⟨⟨y, hm⟩, fun hn => ?_⟩
  have hp : pressure (low A d) c ≤ spatial A d c := by
    apply pressure_le hn
    intro z hz
    have hh := le_spatial h hz.1 d c
    unfold capped at hh
    rw [min_eq_right hz.2] at hh
    exact hh
  exact lt_of_le_of_lt hp (hgap.trans_le (ey.trans_le (le_pressure (compact_high h d) hm c)))

theorem cheaper (gap : Strict A d c) (h : IsCompact A) (ne : A.Nonempty) (hc : 0 < c) :
    ∃ x ∈ low A d, ∀ y ∈ high A d, x.2 < y.2 := by
  obtain ⟨x, hx, hmin⟩ := h.exists_isMinOn ne continuous_snd.continuousOn
  have upper : stationary A d c ≤ d - c * x.2 := by
    apply stationary_le ne
    intro z hz
    have b : ∀ w ∈ A, x.2 ≤ w.2 := fun _ hw => hmin hw
    have hs := hull_cost_bound b z hz
    unfold capped
    linarith only [min_le_left d z.1, mul_le_mul_of_nonneg_left hs hc.le]
  have best : ∀ y ∈ high A d, x.2 < y.2 := by
    intro y hy
    have lt := (le_spatial h hy.1 d c).trans_lt (lt_of_lt_of_le gap upper)
    unfold capped at lt
    rw [min_eq_left hy.2] at lt
    by_contra! he
    linarith only [lt, mul_le_mul_of_nonneg_left he hc.le]
  refine ⟨x, ⟨hx, ?_⟩, best⟩
  change x.1 ≤ d
  by_contra! ex
  exact (lt_irrefl x.2) (best x ⟨hx, ex.le⟩)

theorem cross (gap : Strict A d c) (h : IsCompact A) (ne : A.Nonempty) (hc : 0 < c) :
    ∃ u, c < u ∧ (low A d).Nonempty ∧ (high A d).Nonempty ∧
          pressure (low A d) u = pressure (high A d) u := by
  obtain ⟨hn, win⟩ := gap.high_wins h ne
  obtain ⟨x, hx, cheaper⟩ := gap.cheaper h ne hc
  have hl : (low A d).Nonempty := ⟨x, hx⟩
  have kl := compact_low h d
  have kh := compact_high h d
  obtain ⟨y, hy, cost⟩ := kh.exists_isMinOn hn continuous_snd.continuousOn
  obtain ⟨z, _, size⟩ := kh.exists_isMaxOn hn continuous_fst.continuousOn
  have dy := sub_pos.mpr (cheaper y hy)
  obtain ⟨b, hb⟩ := exists_gt (max c ((z.1 - x.1) / (y.2 - x.2)))
  have hcb := lt_of_le_of_lt (le_max_left _ _) hb
  have hb' := (div_lt_iff₀ dy).mp (lt_of_le_of_lt (le_max_right _ _) hb)
  have win' : pressure (high A d) b < pressure (low A d) b := by
    obtain ⟨p, hp, he, _⟩ := pressure_attained kh hn b
    rw [he]
    apply lt_of_lt_of_le _ (le_pressure kl hx b)
    have hp' : p.1 ≤ z.1 := size hp
    have hp'' : y.2 ≤ p.2 := cost hp
    unfold line
    linarith only [hb', hp', mul_le_mul_of_nonneg_left hp'' (hc.trans hcb).le]
  have cont := (pressure_continuous kl).sub (pressure_continuous kh)
  obtain ⟨u, hu, e⟩ := intermediate_value_Ioo hcb.le cont.continuousOn
    (show (0 : ℝ) ∈ Ioo (pressure (low A d) c - pressure (high A d) c)
      (pressure (low A d) b - pressure (high A d) b) from
      ⟨sub_neg.mpr (win hl), sub_pos.mpr win'⟩)
  exact ⟨u, hu.1, hl, hn, sub_eq_zero.mp e⟩

theorem contact (gap : Strict A d c) (h : IsCompact A) (ne : A.Nonempty) (hc : 0 < c) :
    ∃ u s, c < u ∧ Contact A d u s := by
  obtain ⟨u, hcu, hl, hh, cross⟩ := gap.cross h ne hc
  have hu := hc.trans hcu
  let s := (d - pressure (low A d) u) / u
  have ea : pressure (low A d) u = d - u * s := by
    dsimp [s]
    rw [mul_div_cancel₀ _ hu.ne']
    ring
  have eb := cross.symm.trans ea
  have hs : ∀ z ∈ A, line u z ≤ d - u * s := by
    intro z hz
    rcases le_total z.1 d with hd | hd
    · exact (le_pressure (compact_low h d) ⟨hz, hd⟩ u).trans_eq ea
    · exact (le_pressure (compact_high h d) ⟨hz, hd⟩ u).trans_eq eb
  have upper := supporting_upper ne hc.le hcu.le hs
  have missing : (d,s) ∉ A := by
    intro hm
    have hi := le_spatial h hm d c
    simp only [capped, min_self] at hi
    exact (not_le_of_gt gap) (upper.trans hi)
  have off : ∀ z ∈ A, line u z = d - u * s → z.1 ≠ d := by
    intro z hz e he
    unfold line at e
    rw [he] at e
    have e' : z.2 = s := mul_left_cancel₀ hu.ne' (by linarith only [e])
    exact missing ((show z = (d,s) from Prod.ext he e') ▸ hz)
  obtain ⟨x, hx, ex, _⟩ := pressure_attained (compact_low h d) hl u
  obtain ⟨y, hy, ey, _⟩ := pressure_attained (compact_high h d) hh u
  have el := ex.symm.trans ea
  have er := ey.symm.trans eb
  exact ⟨u, s, hcu, hu, hs,
    ⟨x, hx.1, lt_of_le_of_ne hx.2 (off x hx.1 el), el⟩,
    ⟨y, hy.1, lt_of_le_of_ne hy.2 (off y hy.1 er).symm, er⟩, missing⟩

end Strict
end HolomorphicSpectra
