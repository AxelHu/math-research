import RealMultipliers.WeightedScale

/-! A lower-endpoint criterion for any finite family with the derivative
cap and a matching supply of counterexamples at every large window. -/

noncomputable section
open Filter Topology
namespace RealMultipliers
open WeightedScale

variable {ι : Type*} [Finite ι] [DecidableEq ι] {Ω : Set ℂ} {φ : ι → ℂ → ℂ}
    {r δ α : ℝ}

def LowerEndpoint (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (α δ : ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∃ k : ℕ,
    IsLeast {j : ℕ | Determines Ω φ δ n j} k ∧
      |(k:ℝ) - (Real.log n - Real.log (Real.log n))/α| ≤ B

theorem Family.lower_endpoint (F : Family Ω φ) (hr : 0 < r) (hs : r < 1)
    (hcap : LocalCap Ω φ r) (hδ : 0 < δ)
    (hw : ∃ U : ℝ, 0 < U ∧ ∀ᶠ k : ℕ in atTop,
      ∀ n : ℕ, U*k/r^k ≤ n → ¬Determines Ω φ δ n k) :
    LowerEndpoint Ω φ (-Real.log r) δ := by
  classical
  let α := -Real.log r
  have ha : 0 < α := neg_pos.mpr (Real.log_neg hr hs)
  obtain ⟨L,hL,hu⟩ := F.weighted_window hr hs hcap hδ
  obtain ⟨U,hU,hl⟩ := hw
  obtain ⟨B,hB,hscale⟩ := invert hr ha rfl hL hU
  obtain ⟨K,hK⟩ := eventually_atTop.mp hl
  have hk : ∀ᶠ n : ℕ in atTop, U*K/r^K ≤ n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have ht : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  refine ⟨B+2, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0,hk,ht] with n hn hn' ht'
  let t := center α n + B
  have ht0 : 0 ≤ t := add_nonneg
    ((div_nonneg (zero_le_one.trans ht') (by positivity)).trans (center_bounds ha ht').1) hB
  have he := hscale n (by positivity) ht'
  have htest := hu n hn (⌈t⌉₊+1) (Nat.succ_pos _) ((he _).1
    ((Nat.le_ceil t).trans (by simp)))
  have h : ∃ k : ℕ, Determines Ω φ δ n k := ⟨_,htest⟩
  have hmin := Nat.find_spec h
  have hus : (Nat.find h : ℝ) ≤ ((⌈t⌉₊+1 : ℕ):ℝ) := by
    exact_mod_cast Nat.find_min' h htest
  have hlo : K < Nat.find h :=
    lt_of_not_ge (fun hj => hK K le_rfl n hn' (hmin.mono hj))
  have hl' : center α n - B < Nat.find h :=
    lt_of_not_ge (fun hj => hK _ hlo.le n ((he _).2 hj) hmin)
  refine ⟨Nat.find h, ⟨hmin, fun _ hj => Nat.find_min' h hj⟩, ?_⟩
  change |(Nat.find h:ℝ) - center α n| ≤ B+2
  have hc := Nat.ceil_lt_add_one ht0
  rw [Nat.cast_add, Nat.cast_one] at hus
  unfold t at hc
  rw [abs_le]
  constructor <;> linarith

end RealMultipliers
