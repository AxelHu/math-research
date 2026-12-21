import ContactProfiles.Tilt
import ContactProfiles.Maximum
import ContactProfiles.Power

/-! A finite-scale comparison in both directions. The reverse implication
uses a maximizer for a concave height penalty and its supporting tangent. -/

noncomputable section
open Set

namespace ContactProfiles.Section

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (S : Section X E)

/-- A local upper bound on the complementary power of the height. -/
def HeightBound (γ B : ℝ) : Prop :=
  ∃ τ > 0, ∀ t : ℝ, 0 < t → t ≤ τ → S.omega t ^ (1 - γ) ≤ B * t

namespace Anchor

variable {S} (a : Anchor S)

/-- A local upper bound on the sublevel displacement. -/
def RadiusBound (γ C : ℝ) : Prop :=
  ∃ β > 0, ∀ b : ℝ, 0 < b → b ≤ β → a.H b ≤ C * b ^ γ

variable [CompactSpace X]

/-- The upper bound in the normalized scale. -/
theorem upper [ProperSpace E] {γ C B : ℝ} (hγ : γ < 1)
    (hC : 0 ≤ C) (hCB : C < B) (h : a.RadiusBound γ C) : S.HeightBound γ B := by
  obtain ⟨L, hL, hLB⟩ := slack_factor hC hCB
  obtain ⟨β, hβ, hR⟩ := h
  obtain ⟨τ, hτ, hshift⟩ := a.from_contact hL
  obtain ⟨σ, hσ, hsmall⟩ := S.small_contacts hβ
  refine ⟨min τ σ, lt_min hτ hσ, ?_⟩
  intro t ht ht'
  rcases (S.omega_nonneg t).eq_or_lt with h0 | ho
  · rw [← h0, Real.zero_rpow (sub_pos.mpr hγ).ne']
    exact mul_nonneg (hC.trans hCB.le) ht.le
  obtain ⟨x, _, p, hp, hc, heq⟩ := S.attained isClosed_univ ho
  change S.F x = S.omega t at heq
  rw [← heq] at ho ⊢
  have hxc : S.F x ≤ β := hsmall x p (hp.trans (le_min_iff.mp ht').2) hc
  have hxr := (a.radius_le_H (le_refl (S.F x))).trans (hR (S.F x) ho hxc)
  rw [Real.rpow_sub ho, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos ho _)]
  calc
    _ ≤ a.radius x * (L * ‖p‖) := hshift x p (hp.trans (le_min_iff.mp ht').1) hc
    _ ≤ C * S.F x ^ γ * (L * t) :=
      mul_le_mul hxr (mul_le_mul_of_nonneg_left hp (zero_lt_one.trans hL).le)
        (mul_nonneg (zero_lt_one.trans hL).le (norm_nonneg _))
        (mul_nonneg hC (Real.rpow_nonneg ho.le _))
    _ = C * L * t * S.F x ^ γ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLB.le ht.le)
      (Real.rpow_nonneg ho.le _)

/-- Every linear winner at a small tilt stays below its critical height
when the height bound has a strict gap. -/
theorem winners_below {γ C B : ℝ} (hγ : 0 < γ) (hγ' : γ < 1)
    (hC : 0 < C) (hB : 0 ≤ B) (hBC : B < C * γ) (h : S.HeightBound γ B) :
    ∃ β > 0, ∀ x, 0 < S.F x → S.F x ≤ β →
      ∀ p : E, S.A a.r p = 0 → ‖p‖ = 1 →
      ∀ y, S.Wins y ((S.F x ^ (1 - γ) / (C * γ)) • p) → S.F y < S.F x := by
  obtain ⟨L, hL, hLB⟩ := slack_factor hB hBC
  have hL0 := zero_lt_one.trans hL
  obtain ⟨τ, hτ, hadj⟩ := a.to_contact hL
  obtain ⟨σ, hσ, hH⟩ := h
  have hq := sub_pos.mpr hγ'
  have hCg := mul_pos hC hγ
  let u := min τ (σ / L)
  have hu : 0 < u := lt_min hτ (div_pos hσ hL0)
  let β := (u * (C * γ)) ^ (1 - γ)⁻¹
  have hβ : 0 < β := Real.rpow_pos_of_pos (mul_pos hu hCg) _
  refine ⟨β, hβ, ?_⟩
  intro x hx hxβ p hp hn y hw
  let t := S.F x ^ (1 - γ) / (C * γ)
  have ht : 0 < t := div_pos (Real.rpow_pos_of_pos hx _) hCg
  have ht' : t ≤ u := by
    apply (div_le_iff₀ hCg).mpr
    have he := Real.rpow_le_rpow hx.le hxβ hq.le
    dsimp only [β] at he
    rwa [Real.rpow_inv_rpow (mul_pos hu hCg).le hq.ne'] at he
  have hnorm : ‖t • p‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht.le, hn, mul_one]
  have htr : S.A a.r (t • p) = 0 := by rw [map_smul, hp, smul_zero]
  have hΩ := hadj y (t • p) (hnorm.le.trans (le_min_iff.mp ht').1) htr hw
  rw [hnorm] at hΩ
  have hbudget : L * t ≤ σ := by
    rw [mul_comm]
    exact (le_div_iff₀ hL0).mp (le_min_iff.mp ht').2
  apply (Real.rpow_lt_rpow_iff (S.nonneg y) hx.le hq).mp
  calc
    _ ≤ S.omega (L * t) ^ (1 - γ) := Real.rpow_le_rpow (S.nonneg y) hΩ hq.le
    _ ≤ B * (L * t) := hH _ (mul_pos hL0 ht) hbudget
    _ = B * L * t := by ring
    _ < C * γ * t := mul_lt_mul_of_pos_right hLB ht
    _ = S.F x ^ (1 - γ) := mul_div_cancel₀ _ hCg.ne'

/-- A local penalized maximum with positive excess cannot occur. Every
global affine winner would lie strictly below it and hence belong to the
same sublevel set, forcing the penalized point to be a winner as well. -/
theorem lower {γ C B : ℝ} (hγ : 0 < γ) (hγ' : γ < 1)
    (hC : 0 < C) (hB : 0 ≤ B) (hBC : B < C * γ) (h : S.HeightBound γ B) :
    a.RadiusBound γ C := by
  obtain ⟨β, hβ, hwin⟩ := a.winners_below hγ hγ' hC hB hBC h
  refine ⟨β, hβ, ?_⟩
  intro b hb hb'
  apply a.H_le hb.le
  intro z hz
  apply a.radius_le (mul_pos hC (Real.rpow_pos_of_pos hb _)).le
  intro p hp hn
  let score (x : X) := -(S.A x p) - C * S.F x ^ γ
  have hcont : Continuous score :=
    (S.continuous_eval p).neg.sub (continuous_const.mul
      (S.continuous_F.rpow_const fun _ => Or.inr hγ.le))
  obtain ⟨x, hx, hmax⟩ :=
    (isClosed_le S.continuous_F (continuous_const (y := b))).isCompact.exists_isMaxOn
      ⟨z, hz⟩ hcont.continuousOn
  have hzx : score z ≤ score x := hmax hz
  by_contra! hbad
  have hpos : 0 < score x := by
    apply lt_of_lt_of_le _ hzx
    exact sub_pos.mpr ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (S.nonneg z) hz hγ.le) hC.le).trans_lt hbad)
  have hxpos : 0 < S.F x := by
    refine lt_of_le_of_ne (S.nonneg x) ?_
    intro hzero
    have hz' := a.unique x hzero.symm
    rw [hz'] at hpos
    simp [score, hp, a.zero, Real.zero_rpow hγ.ne'] at hpos
  let t := S.F x ^ (1 - γ) / (C * γ)
  have ht : 0 < t := div_pos (Real.rpow_pos_of_pos hxpos _) (mul_pos hC hγ)
  letI : Nonempty X := ⟨a.r⟩
  obtain ⟨y, hy⟩ := S.winner (t • p)
  have hx' : S.F x ≤ b := hx
  have hbelow := hwin x hxpos (hx'.trans hb') p hp hn
  have hyx : S.F y < S.F x := hbelow y hy
  have hscore : score y ≤ score x := hmax (hyx.le.trans hx')
  have htan : t * (C * S.F y ^ γ - C * S.F x ^ γ) ≤ S.F y - S.F x :=
    tangent_scaled hxpos (S.nonneg y) hγ hγ' hC
  have hxwin : S.Wins x (t • p) := by
    intro w
    apply le_trans _ (hy w)
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    dsimp only [score] at hscore
    linarith [mul_le_mul_of_nonneg_left hscore ht.le]
  exact (lt_irrefl _) (hbelow x hxwin)

end Anchor
end ContactProfiles.Section
