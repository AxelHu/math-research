import ContactProfiles.Locality
import ContactProfiles.Radius
import Mathlib.Tactic.Ring

/-! The intercept adjustment costs an arbitrarily small relative error in
both directions. The proof is uniform in the direction of the tilt. -/

noncomputable section
open Set

namespace ContactProfiles.Section

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (S : Section X E)

def Wins (x : X) (p : E) : Prop := ∀ y, S.F x + S.A x p ≤ S.F y + S.A y p

theorem wins_of_contact {x : X} {p : E} (h : S.Contact x p) : S.Wins x p := by
  intro y
  rw [h.2]
  exact h.1 y

theorem winner [CompactSpace X] [Nonempty X] (p : E) : ∃ x, S.Wins x p := by
  obtain ⟨x, _, h⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (S.continuous_F.add (S.continuous_eval p)).continuousOn
  exact ⟨x, fun y => h (mem_univ y)⟩

namespace Anchor

variable {S} (a : Anchor S)

theorem win_bound {x : X} {p : E} (h : S.Wins x p) :
    S.F x ≤ ‖S.A a.r - S.A x‖ * ‖p‖ := by
  have hr := h a.r
  rw [a.zero, zero_add] at hr
  calc
    S.F x ≤ (S.A a.r - S.A x) p := by rw [ContinuousLinearMap.sub_apply]; linarith
    _ ≤ ‖(S.A a.r - S.A x) p‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ _ := (S.A a.r - S.A x).le_opNorm p

theorem intercept {x : X} {p : E} (h : S.Wins x p) :
    S.Contact x (p + (-(S.F x + S.A x p)) • a.e) := by
  have hx (y : X) : S.F y + S.A y (p + (-(S.F x + S.A x p)) • a.e) =
      S.F y + S.A y p - (S.F x + S.A x p) := by
    rw [map_add, map_smul, a.one, smul_eq_mul, mul_one]
    ring
  constructor
  · intro y
    rw [hx]
    exact sub_nonneg.mpr (h y)
  · rw [hx, sub_self]

variable [CompactSpace X]

/-- A single small budget suffices for every minimizing point. -/
theorem adjustment {L : ℝ} (hL : 1 < L) :
    ∃ τ > 0, ∀ x p, ‖p‖ ≤ τ → S.Wins x p →
      ∀ c : ℝ, |c| ≤ ‖S.A a.r - S.A x‖ * ‖p‖ → ‖p + c • a.e‖ ≤ L * ‖p‖ := by
  let d (x : X) := ‖S.A a.r - S.A x‖
  have hd : Continuous d := (continuous_const.sub S.continuous_A).norm
  have hclosed : IsClosed {x | L ≤ 1 + d x * ‖a.e‖} :=
    isClosed_le continuous_const (continuous_const.add (hd.mul continuous_const))
  have hmiss (z : X) (hz : S.F z = 0) : z ∉ {x | L ≤ 1 + d x * ‖a.e‖} := by
    rw [a.unique z hz]
    simp [d, hL.not_ge]
  obtain ⟨b, hb, hb'⟩ := S.sublevel_gap hclosed hmiss
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hd.continuousOn
  have hm : 0 < max 1 M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨b / max 1 M, div_pos hb hm, ?_⟩
  intro x p hp hw c hc
  have hdx : d x ≤ max 1 M := (hM ⟨x, mem_univ _, rfl⟩).trans (le_max_right _ _)
  have hxb : S.F x ≤ b := calc
    _ ≤ d x * ‖p‖ := a.win_bound hw
    _ ≤ max 1 M * ‖p‖ := mul_le_mul_of_nonneg_right hdx (norm_nonneg _)
    _ ≤ b := by rw [mul_comm]; exact (le_div_iff₀ hm).mp hp
  have hsmall : 1 + d x * ‖a.e‖ < L := lt_of_not_ge (hb' x hxb)
  calc
    _ ≤ ‖p‖ + ‖c • a.e‖ := norm_add_le _ _
    _ = ‖p‖ + |c| * ‖a.e‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖p‖ + (d x * ‖p‖) * ‖a.e‖ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
    _ = (1 + d x * ‖a.e‖) * ‖p‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg _)

/-- A contact projects to a direction annihilating the old zero. -/
theorem from_contact {L : ℝ} (hL : 1 < L) :
    ∃ τ > 0, ∀ x p, ‖p‖ ≤ τ → S.Contact x p → S.F x ≤ a.radius x * (L * ‖p‖) := by
  obtain ⟨τ, hτ, hadj⟩ := a.adjustment hL
  refine ⟨τ, hτ, ?_⟩
  intro x p hp hc
  have hr := hc.1 a.r
  rw [a.zero, zero_add] at hr
  have hshift : |-(S.A a.r p)| ≤ ‖S.A a.r - S.A x‖ * ‖p‖ := by
    rw [abs_neg, abs_of_nonneg hr]
    exact (le_add_of_nonneg_left (S.nonneg x)).trans (S.contact_estimate hc)
  let q := p + (-(S.A a.r p)) • a.e
  have hq (y : X) : S.A y q = S.A y p - S.A a.r p := by
    simp [q, a.one, sub_eq_add_neg]
  have hqr : S.A a.r q = 0 := by rw [hq, sub_self]
  calc
    _ ≤ -(S.A x q) := by rw [hq]; linarith [hc.2]
    _ ≤ ‖S.A x q‖ := by rw [Real.norm_eq_abs]; exact neg_le_abs _
    _ ≤ a.radius x * ‖q‖ := a.eval_le x q hqr
    _ ≤ _ := mul_le_mul_of_nonneg_left (hadj x p hp (S.wins_of_contact hc) _ hshift)
      (a.radius_nonneg _)

/-- Every winning point for an intrinsic direction gives an admissible
ambient contact, including all ties. -/
theorem to_contact {L : ℝ} (hL : 1 < L) :
    ∃ τ > 0, ∀ x p, ‖p‖ ≤ τ → S.A a.r p = 0 → S.Wins x p →
      S.F x ≤ S.omega (L * ‖p‖) := by
  obtain ⟨τ, hτ, hadj⟩ := a.adjustment hL
  refine ⟨τ, hτ, ?_⟩
  intro x p hp hpr hw
  have hr := hw a.r
  rw [a.zero, hpr, add_zero] at hr
  have hshift : |-(S.F x + S.A x p)| ≤ ‖S.A a.r - S.A x‖ * ‖p‖ := by
    rw [abs_of_nonneg (neg_nonneg.mpr hr)]
    have hh := (S.A a.r - S.A x).le_opNorm p
    rw [Real.norm_eq_abs, ContinuousLinearMap.sub_apply, hpr] at hh
    exact (show -(S.F x + S.A x p) ≤ 0 - S.A x p by linarith [S.nonneg x]).trans
      ((le_abs_self _).trans hh)
  exact S.le_omega (hadj x p hp hw _ hshift) (a.intercept hw)

end Anchor
end ContactProfiles.Section
