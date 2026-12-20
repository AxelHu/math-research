import RealMultipliers.Cost

/-! Simultaneous sharpness of the length and adjacent-transposition lower
bounds. For the real example this conclusion is about the actual periodic
multipliers at every large k. It covers any prescribed fixed discrepancy. -/
noncomputable section
open Filter Topology
namespace RealMultipliers.Example
open Letter Keys Blocks Finset
variable {r b c H δ : ℝ} {ℓ m D : ℕ}

def Separated (r b c δ C : ℝ) (k : ℕ) : Prop :=
  ∃ (u v : List Letter) (s : ℕ), u ≠ [] ∧ v ≠ [] ∧ Matched k u v ∧ Swaps s u v ∧
    (u.length : ℝ) ≤ C / r^k ∧ (s : ℝ) ≤ C / (k*r^k) ∧
    ∀ j : ℕ, ∀ x ∈ disk, ∀ y ∈ disk,
      word (maps r b c) (u ++ List.replicate j R) x = x →
      word (maps r b c) (v ++ List.replicate j R) y = y →
      δ < ‖deriv (word (maps r b c) (u ++ List.replicate j R)) x /
        deriv (word (maps r b c) (v ++ List.replicate j R)) y - 1‖

namespace Parameters
variable (A : Parameters r b c)
include A

theorem realize (hH : 0 < H) (hδ : δ+1 < Real.exp H)
    (hm : 0 < m) (hℓ : m ≤ ℓ) (hD : ℓ+3 ≤ D*m)
    (hscale : budget r ℓ m ≤ 1) (hguard : 4*r^(ℓ+3) ≤ unitGain r b c) :
    Separated r b c δ (6*(D*(H / unitGain r b c + 1))) (ℓ+3) := by
  have hr := A.pos
  obtain ⟨n, hn, he, he'⟩ := repetitions hH A.unit_pos (budget_pos hr _ hm) hscale
  let u := padded R F G ℓ (range m) false
  let v := padded R F G ℓ (range m) true
  obtain ⟨hlen, hmat, hsw⟩ := padded_certificate R F G ℓ (range m)
  rw [card_range] at hlen hsw
  have hu : copies u n ≠ [] := by
    apply List.ne_nil_of_length_pos
    unfold u
    rw [copies_length, hlen]
    positivity
  have hv : copies v n ≠ [] := by
    apply List.ne_nil_of_length_pos
    unfold v
    rw [copies_length, ← hmat.length, hlen]
    positivity
  refine ⟨copies u n, copies v n, _, hu, hv, hmat.repeated n,
    swaps_repeat hsw n, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    exact (length_cost hr A.small hD n).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he' (by positivity)) (by norm_num))
  · rw [le_div_iff₀ (by positivity), ← mul_assoc]
    apply (slot_cost hr A.small hD n).trans
    apply (mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg D)).trans
    have hW := A.unit_pos
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · intro j x hx y hy fx fy
    have h := ((A.batch_bound hm hℓ hguard).repeated A n).mono he
    have hpad := h.append A (Gain.constant r b c j)
    rw [add_zero] at hpad
    have hu' : copies u n ++ List.replicate j R ≠ [] := by simp [hu]
    have hv' : copies v n ++ List.replicate j R ≠ [] := by simp [hv]
    have hg := hpad.at_fixed A hu' hv' hx hy fx fy
    have he1 := hδ.trans_le hg
    refine lt_of_lt_of_le ?_ (norm_sub_norm_le _ _)
    rw [norm_one]
    linarith

theorem separation (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, Separated r b c δ C k := by
  let H := Real.log (δ+2)
  have hH := Real.log_pos (show 1 < δ+2 by linarith)
  have hδ' : δ+1 < Real.exp H := by
    unfold H; rw [Real.exp_log (by positivity)]; linarith
  obtain ⟨D, hD, h⟩ := schedules A.pos A.small
  have ht : Tendsto (fun ℓ : ℕ => 4*r^(ℓ+3)) atTop (𝓝 0) := by
    simp only [pow_add]
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one A.pos.le A.small).mul_const
      (r^3)).const_mul 4
  obtain ⟨K, hK⟩ := eventually_atTop.mp (h.and (ht.eventually_lt_const A.unit_pos))
  have hw := A.unit_pos
  refine ⟨6 * (D * (H / unitGain r b c + 1)), by unfold H; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (K+3)] with k hk
  obtain ⟨⟨m, hm, hl, hd, hq⟩, hg⟩ := hK (k-3) (by omega)
  simpa only [Nat.sub_add_cancel (by omega : 3 ≤ k)] using
    A.realize hH hδ' hm hl hd hq hg.le

end Parameters
end RealMultipliers.Example
