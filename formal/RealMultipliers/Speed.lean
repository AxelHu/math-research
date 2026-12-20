import RealMultipliers.WeightEdit
import Mathlib.Analysis.Complex.AbsMax

/-! A derivative cap near the invariant compact set automatically separates
the nonlinear letters by a strict gap. An estimate for distances on the
entire domain need not be assumed. -/

noncomputable section
open Set Filter Topology
namespace RealMultipliers
open Discount

variable {ι : Type*} {Ω : Set ℂ} {φ : ι → ℂ → ℂ} {r θ : ℝ} {a : ι → ℝ}

/-- A uniform upper bound on the derivative in a neighborhood of each point
of the compact set. The neighborhoods may depend on the letter. -/
def LocalCap (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (r : ℝ) : Prop :=
  ∀ i, ∀ z ∈ core Ω φ, ∀ᶠ y in 𝓝 z, ‖deriv (φ i) y‖ ≤ r

structure Speeds (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (r θ : ℝ) (a : ι → ℝ) : Prop where
  family : Family Ω φ
  pos : 0 < r
  small : r < 1
  lower : 0 < θ
  strict : θ < 1
  rates : ∀ i, a i = θ ∨ (a i = 1 ∧
    ∀ x ∈ core Ω φ, ∀ y ∈ core Ω φ, deriv (φ i) x = deriv (φ i) y)
  cap : ∀ i, ∀ z ∈ core Ω φ, ‖deriv (φ i) z‖ ≤ r * a i

theorem Family.at_cap (F : Family Ω φ) (i : ι) {x : ℂ} (hx : x ∈ Ω)
    (h : ∀ᶠ y in 𝓝 x, ‖deriv (φ i) y‖ ≤ r) (he : ‖deriv (φ i) x‖ = r) :
    ∀ z ∈ Ω, deriv (φ i) z = deriv (φ i) x := by
  have ha := (F.letter i).hol.deriv
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ (deriv (φ i)) y :=
    (F.domain.op.eventually_mem hx).mono fun _ hy => (ha _ hy).differentiableAt
  have hm : IsLocalMax (norm ∘ deriv (φ i)) x :=
    h.mono fun _ hy => hy.trans he.symm.le
  have hloc := Complex.eventually_eq_of_isLocalMax_norm hd hm
  exact fun _ hz => ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    F.domain.conn.isPreconnected hx hloc hz

theorem Family.speeds [Finite ι] (F : Family Ω φ) (hr : 0 < r) (hs : r < 1)
    (hc : LocalCap Ω φ r) : ∃ θ a, Speeds Ω φ r θ a := by
  classical
  have hmax : ∀ i, ∃ x ∈ core Ω φ, ∀ y ∈ core Ω φ,
      ‖deriv (φ i) y‖ ≤ ‖deriv (φ i) x‖ := by
    intro i
    obtain ⟨x, hx, he⟩ := F.core_compact.exists_isMaxOn F.core_nonempty
      (((F.letter i).hol.deriv.mono F.core_subset).continuousOn.norm)
    exact ⟨x, hx, fun _ hy => he hy⟩
  choose x hx hm using hmax
  let b := fun i => ‖deriv (φ i) (x i)‖
  have hb : ∀ i, b i ≤ r := fun i => (hc i _ (hx i)).self_of_nhds
  let S := insert (r/2) (range b ∩ Iio r)
  have hn : S.Nonempty := ⟨_, mem_insert _ _⟩
  have hfin : S.Finite := ((finite_range b).inter_of_left _).insert _
  obtain ⟨s, hs', hu⟩ := hfin.isCompact.exists_isMaxOn hn continuousOn_id
  have hpos : 0 < s := (half_pos hr).trans_le (hu (mem_insert _ _))
  have hlt : s < r := by
    rcases hs' with h | h
    · exact h.symm ▸ half_lt_self hr
    · exact h.2
  let a := fun i => if b i = r then (1 : ℝ) else s/r
  refine ⟨s/r, a, F, hr, hs, by positivity, (div_lt_one hr).mpr hlt, ?_, ?_⟩
  · intro i
    by_cases he : b i = r
    · have h := F.at_cap i (F.core_subset (hx i)) (hc i _ (hx i)) he
      exact Or.inr ⟨if_pos he, fun _ hp _ hq =>
        (h _ (F.core_subset hp)).trans (h _ (F.core_subset hq)).symm⟩
    · exact Or.inl (if_neg he)
  · intro i z hz
    apply (hm i _ hz).trans
    change b i ≤ r * (if b i = r then (1 : ℝ) else s/r)
    split
    · simpa using hb i
    · rename_i he
      rw [mul_div_cancel₀ _ hr.ne']
      exact hu (show b i ∈ S from Or.inr ⟨mem_range_self i, lt_of_le_of_ne (hb i) he⟩)

end RealMultipliers
