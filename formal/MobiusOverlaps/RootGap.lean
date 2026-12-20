import MobiusOverlaps.Weighted

/-! Strict root separation simultaneously for ordinary pressure
and all the weighted pressures in the low-order formula. -/

noncomputable section
open Set Real Filter Topology
namespace MobiusOverlaps.Example

def IsRoot (Z : ℕ → ℝ → ℝ) (s : ℝ) : Prop :=
  0 ≤ s ∧ Tendsto (average Z s) atTop (𝓝 0)

def UniqueRoot (Z : ℕ → ℝ → ℝ) (s : ℝ) : Prop :=
  IsRoot Z s ∧ ∀ t, IsRoot Z t → t = s

theorem root_from_pressure {Z : ℕ → ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < log 2 + b)
    (limit : ∀ s : ℝ, 0 ≤ s → Tendsto (average Z s) atTop (𝓝 (pressure (a*s)+b))) :
    ∃ s, UniqueRoot Z s ∧ ((log 2+b)/a)/log 25 ≤ s ∧ s ≤ ((log 2+b)/a)/log 9 := by
  obtain ⟨s,hs,zero,lo,hi,unique⟩ := scaled_crossing ha hb
  have z := limit s hs
  rw [zero] at z
  exact ⟨s,⟨⟨hs,z⟩,fun t ht => unique t ht.1
    (tendsto_nhds_unique (limit t ht.1) ht.2)⟩,lo,hi⟩

theorem weighted_gap {r : ℝ} (hr : r < 1) :
    ∃ s t, UniqueRoot (intrinsicSum r) s ∧ UniqueRoot (fullSum r) t ∧
      s ≤ log 2 / log 9 ∧ log 2 / log 9 < (2*log 2)/log 25 ∧
      (2*log 2)/log 25 ≤ t := by
  have a := sub_pos.mpr hr
  have h₁ : log 2 + -(r*log 2) = (1-r)*log 2 := by ring
  have h₂ : log 2 + (log 2-r*(2*log 2)) = (1-r)*(2*log 2) := by ring
  have c₁ : 0 < log 2 + -(r*log 2) := h₁.symm ▸ mul_pos a log_two_pos
  have c₂ : 0 < log 2 + (log 2-r*(2*log 2)) := by
    rw [h₂]
    exact mul_pos a (mul_pos (by norm_num) log_two_pos)
  obtain ⟨s,hs,_,hi⟩ := root_from_pressure a c₁ (fun _ h => intrinsic_sum_limit hr h)
  obtain ⟨t,ht,lo,_⟩ := root_from_pressure a c₂ (fun _ h => full_sum_limit hr h)
  rw [h₁,mul_div_cancel_left₀ _ a.ne'] at hi
  rw [h₂,mul_div_cancel_left₀ _ a.ne'] at lo
  exact ⟨s,t,hs,ht,hi,exponent_gap,lo⟩

theorem pressure_gap :
    ∃ s t, UniqueRoot partition s ∧ UniqueRoot fullPartition t ∧
      s ≤ log 2 / log 9 ∧ log 2 / log 9 < (2*log 2)/log 25 ∧
      (2*log 2)/log 25 ≤ t := by
  have eq₁ : intrinsicSum 0 = partition := by
    funext n s
    simp [intrinsic_split]
  have eq₂ : fullSum 0 = fullPartition := by
    funext n s
    simp [full_split]
  simpa only [eq₁,eq₂] using weighted_gap (r := 0) zero_lt_one

theorem full_estimate_below_one : 2*log 2/log 25 < 1 := by
  apply (div_lt_one log_twentyfive_pos).mpr
  have h := log_lt_log (by norm_num : (0:ℝ) < 2^2) (by norm_num : (2 : ℝ)^2 < 25)
  rw [log_pow] at h
  norm_num at h
  exact h

theorem entropy_quotient_gap {χ : ℝ} (lo : bits 9 ≤ χ) (hi : χ ≤ bits 25) :
    min 1 (1 / χ) ≤ log 2 / log 9 ∧
      log 2 / log 9 < (2*log 2)/log 25 ∧ (2*log 2)/log 25 ≤ min 1 (2 / χ) := by
  have b := log_two_pos
  have h9 := log_nine_pos
  have h25 := log_twentyfive_pos
  have pos : 0 < χ := (div_pos h9 b).trans_le lo
  unfold bits at lo hi
  rw [div_le_iff₀ b] at lo
  rw [le_div_iff₀ b] at hi
  refine ⟨(min_le_right _ _).trans ((div_le_div_iff₀ pos h9).mpr ?_),exponent_gap,
    le_min full_estimate_below_one.le ((div_le_div_iff₀ h25 pos).mpr ?_)⟩ <;> linarith

end MobiusOverlaps.Example
