import PinnedProfiles.Costs

/-! Fixed parameters can be chosen before the angular tests or finite trees are known. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


variable {Γ : Type*} [Fintype Γ]

/-- The restrictions on δ,ζ and c=C₀−5 are separate from those on C=C_* and
the common power P of L, so the last two may be enlarged afterwards. -/
structure Gaps (d v s δ ζ : ℝ) (c : ℕ) : Prop where
  dim : 0 ≤ d
  rank : v ≤ d-1
  pos : 0 < ζ
  tiny : 18*ζ ≤ 1
  length : 7*d ≤ ζ*((c:ℝ)+5)
  gap : δ+(18*d+7)*ζ ≤ s+v-d

theorem choose_gaps {d v s δ : ℝ} (hd : 0 ≤ d) (hv : v ≤ d-1) (hδ : 0 < δ)
    (hg : δ < s+v-d) :
    ∃ ζ : ℝ, d*ζ < δ/4 ∧ ∀ᶠ c : ℕ in Filter.atTop, Gaps d v s δ ζ c := by
  let ζ := min (1/18) (min (δ/(4*(d+1))) ((s+v-d-δ)/(18*d+7)))
  have hz : 0 < ζ := by
    unfold ζ
    have := sub_pos.mpr hg
    positivity
  have hζ : ζ ≤ 1/18 := min_le_left _ _
  have h₁ : ζ ≤ δ/(4*(d+1)) := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : ζ ≤ (s+v-d-δ)/(18*d+7) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ζ,by linarith only [(le_div_iff₀ (by positivity)).mp h₁,hz],?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (Filter.eventually_ge_atTop (7*d/ζ))] with c hc
  exact ⟨hd,hv,hz,by linarith,by linarith only [(div_le_iff₀ hz).mp hc,hz],
    by linarith only [(le_div_iff₀ (by positivity)).mp h₂]⟩

theorem choose_power (Γ : Type*) [Fintype Γ] (C : ℝ) :
    ∀ᶠ P : ℕ in Filter.atTop, (gridCost Γ:ℝ)+9+C ≤ P :=
  tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop _)

theorem power_min {P : ℕ} {C : ℝ} (hc : 0 ≤ C) (hp : (gridCost Γ:ℝ)+9+C ≤ P) :
    1 ≤ (P:ℝ) := by linarith only [hc,hp,Nat.cast_nonneg (α:=ℝ) (gridCost Γ)]

theorem exp_budget {P b n : ℕ} (h : two ((P:ℝ)*b) ≤ scale n) :
    (P:ℝ)*b ≤ scale n := by
  have hh := two_nat_bound (P*b)
  rw [Nat.cast_mul] at hh
  linarith only [hh,h]

end PinnedProfiles
