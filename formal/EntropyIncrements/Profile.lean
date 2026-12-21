import EntropyIncrements.RealData

/-!
# Elementary consequences of the single-channel data

A nonconstant input has a last positive maximum of the entropy
derivative. The score order at a common scale also orders the
terminal entropies.
-/

open Finset Filter Real
open scoped Topology
noncomputable section

namespace EntropyIncrements

namespace Profile

variable {H : ℝ} (A : Profile H)

def f (t : ℝ) := 1 - A.M t

theorem df (t : ℝ) : HasDerivAt A.F (A.f t) t := A.derivative t

theorem nonneg (t : ℝ) : 0 ≤ A.f t := sub_nonneg.mpr (A.unit t).2

theorem lt_one (t : ℝ) : A.f t < 1 := sub_lt_self _ (A.unit t).1

theorem cont : Continuous A.f := continuous_const.sub A.continuous

theorem bot : Tendsto A.f atBot (𝓝 0) := by
  simpa only [sub_self] using (tendsto_const_nhds (x := (1:ℝ))).sub A.left

theorem top : Tendsto A.f atTop (𝓝 0) := by
  simpa only [sub_self] using (tendsto_const_nhds (x := (1:ℝ))).sub A.right

theorem mono : Monotone A.F := monotone_of_hasDerivAt_nonneg A.df A.nonneg

theorem F_nonneg (t : ℝ) : 0 ≤ A.F t :=
  le_of_tendsto A.start ((eventually_le_atBot t).mono fun _ h => A.mono h)

theorem F_le (t : ℝ) : A.F t ≤ H :=
  ge_of_tendsto A.finish ((eventually_ge_atTop t).mono fun _ h => A.mono h)

include A in
theorem terminal : 0 ≤ H := (A.F_nonneg 0).trans (A.F_le 0)

theorem positive (hh : 0 < H) : ∃ t, 0 < A.f t := by
  by_contra! hn
  have hm := antitone_of_hasDerivAt_nonpos A.df hn
  have hz (t : ℝ) : A.F t ≤ 0 :=
    ge_of_tendsto A.start ((eventually_le_atBot t).mono fun _ h => hm h)
  exact hh.not_ge (le_of_tendsto' A.finish hz)

/-- We choose the last maximum to expose the decreasing side even
if the set of maximizers is disconnected or has interior. -/
theorem last_peak (hh : 0 < H) :
    ∃ z, 0 < A.f z ∧ (∀ t, A.f t ≤ A.f z) ∧ ∀ t, z < t → A.f t < A.f z := by
  obtain ⟨a,ha⟩ := A.positive hh
  obtain ⟨u,hu⟩ := eventually_atBot.mp (A.bot.eventually_lt_const ha)
  obtain ⟨v,hv⟩ := eventually_atTop.mp (A.top.eventually_lt_const ha)
  have h₀ : a ∈ Set.Icc u v :=
    ⟨le_of_not_ge fun h => (hu a h).false,le_of_not_ge fun h => (hv a h).false⟩
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨a,h₀⟩ A.cont.continuousOn
  have bound (t : ℝ) : A.f t ≤ A.f r := by
    rcases le_total t u with h|h
    · exact (hu t h).le.trans (hm h₀)
    rcases le_total v t with k|k
    · exact (hv t k).le.trans (hm h₀)
    exact hm (show t ∈ Set.Icc u v from ⟨h,k⟩)
  have hc : IsCompact (Set.Icc u v ∩ {s | A.f s = A.f r}) :=
    isCompact_Icc.inter_right (isClosed_eq A.cont continuous_const)
  obtain ⟨z,hz,hmax⟩ := hc.exists_isGreatest ⟨r,hr,rfl⟩
  have he : A.f z = A.f r := hz.2
  refine ⟨z,he.symm ▸ ha.trans_le (hm h₀),fun t => (bound t).trans_eq he.symm,?_⟩
  intro t ht
  rw [he]
  rcases le_total v t with k|k
  · exact (hv t k).trans_le (hm h₀)
  exact lt_of_le_of_ne (bound t) fun e =>
    ht.not_ge (hmax (show t ∈ _ from ⟨⟨hz.1.1.trans ht.le,k⟩,e⟩))

end Profile

namespace RealData

variable {J : Type*} [Fintype J] {w L : J → ℝ} {H : ℝ} (A : RealData w H L)

include A in
theorem part_le (j : J) : L j ≤ H := by
  have hm : Monotone (fun t => A.full.F t - (A.part j).F t) :=
    monotone_of_hasDerivAt_nonneg (fun t =>
      (A.full.derivative t).fun_sub ((A.part j).derivative t))
      (fun t => sub_nonneg.mpr (sub_le_sub_left (A.projection t j) _))
  apply sub_nonneg.mp
  apply ge_of_tendsto' (A.full.finish.sub (A.part j).finish)
  intro t
  have h := A.full.start.sub (A.part j).start
  rw [sub_zero] at h
  exact le_of_tendsto h ((eventually_le_atBot t).mono fun _ h' => hm h')

end RealData
end EntropyIncrements
