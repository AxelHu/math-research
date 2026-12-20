import BooleanMixing.Frequencies

/-! The Stieltjes identity for a cosine law implies a complete description
of its complex zero set, with one positive zero in every gap. -/

noncomputable section
namespace BooleanMixing

open Set Filter Topology

structure Representation where
  b : ℕ → ℝ
  positive : ∀ n, 0 < b n
  mass : HasSum b 1
  transform : ℂ → ℂ
  at_zero : transform 0 = 1
  at_node : ∀ (z : ℂ) i, (frequency i : ℂ)^2 = z^2 →
    transform z = -(b i : ℂ) / 2
  formula : ∀ {z}, Regular z →
    transform z = prefactor z * (lattice b positive mass).complexSeries (z^2)

namespace Representation

variable (L : Representation)

def spectrum : Spectrum := lattice L.b L.positive L.mass

theorem pole (n : ℕ) : L.spectrum.pole n = frequency n ^ 2 := rfl

theorem regular_of_zero {z : ℂ} (hz : L.transform z = 0) : Regular z := by
  constructor
  · intro h
    rw [h, L.at_zero] at hz
    exact one_ne_zero hz
  · intro i h
    rw [L.at_node _ _ h] at hz
    have hn : (L.b i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (L.positive i).ne'
    exact (div_ne_zero (neg_ne_zero.mpr hn) (by norm_num : (2 : ℂ) ≠ 0)) hz

theorem regular_iff {z : ℂ} (hr : Regular z) :
    L.transform z = 0 ↔ L.spectrum.complexSeries (z^2) = 0 := by
  rw [L.formula hr, mul_eq_zero, or_iff_right (prefactor_ne hr)]
  rfl

theorem from_zero {z : ℂ} (hz : L.transform z = 0) :
    ∃ n u, u ∈ L.spectrum.gap n ∧ z^2 = (u : ℂ) ∧ L.spectrum.series u = 0 := by
  have hr := L.regular_of_zero hz
  have he := (L.regular_iff hr).mp hz
  have hp (i : ℕ) : (L.spectrum.pole i : ℂ) ≠ z^2 := by
    rw [L.pole, Complex.ofReal_pow]
    exact hr.2 i
  obtain ⟨n, e, h, _⟩ := L.spectrum.all_zeros hp he
  refine ⟨n, _, h, e, ?_⟩
  apply Complex.ofReal_eq_zero.mp
  rw [← L.spectrum.real_axis, ← e]
  exact he

theorem square_regular {n : ℕ} {u : ℝ} (hu : u ∈ L.spectrum.gap n)
    {z : ℂ} (he : z^2 = (u : ℂ)) : Regular z := by
  constructor
  · have hp := (L.spectrum.pos n).trans hu.1
    intro h
    have h0 := Complex.ofReal_ne_zero.mpr hp.ne'
    rw [h, zero_pow (by decide : 2 ≠ 0)] at he
    exact h0 he.symm
  · intro i hi
    have hg : (L.spectrum.pole i : ℂ) = u := by
      rw [L.pole, Complex.ofReal_pow, hi, he]
    exact L.spectrum.apart hu (sub_eq_zero.mpr (Complex.ofReal_inj.mp hg))

theorem to_zero {n : ℕ} {u : ℝ} (hu : u ∈ L.spectrum.gap n)
    (hs : L.spectrum.series u = 0) {z : ℂ} (he : z^2 = (u : ℂ)) :
    L.transform z = 0 := by
  apply (L.regular_iff (L.square_regular hu he)).mpr
  rw [he, L.spectrum.real_axis, hs, Complex.ofReal_zero]

private theorem square_derivative (z : ℂ) :
    HasDerivAt (fun w : ℂ => w^2) (2*z) z := by
  simpa [pow_two, two_mul] using (hasDerivAt_id' z).mul (hasDerivAt_id' z)

theorem near_regular {z : ℂ} (hz : L.transform z = 0) :
    ∀ᶠ w in 𝓝 z, Regular w := by
  obtain ⟨n, u, hu, he, _⟩ := L.from_zero hz
  obtain ⟨r, hr, h⟩ := L.spectrum.isolation hu
  have ha : Metric.ball (u : ℂ) r ∈ 𝓝 (z^2) := by
    rw [he]
    exact Metric.ball_mem_nhds _ hr
  have ht := (square_derivative z).continuousAt.tendsto
  filter_upwards [ht ha, eventually_ne_nhds (L.regular_of_zero hz).1] with w hw hw0
  refine ⟨hw0, ?_⟩
  intro i hi
  have hpos := norm_pos_iff.mp (hr.trans_le (h i (w^2) hw))
  rw [L.pole, Complex.ofReal_pow, hi, sub_self] at hpos
  exact hpos rfl

theorem simple {z : ℂ} (hz : L.transform z = 0) :
    deriv L.transform z ≠ 0 := by
  have hr := L.regular_of_zero hz
  obtain ⟨n, u, hu, he, hs⟩ := L.from_zero hz
  obtain ⟨d, hd, h⟩ := L.spectrum.gap_deriv hu
  rw [← he] at h
  have ht := h.comp z (square_derivative z)
  have hf := (prefactor_diff hr.1).hasDerivAt.mul ht
  have heq : L.transform =ᶠ[𝓝 z] (fun w => prefactor w * L.spectrum.complexSeries (w^2)) :=
    (L.near_regular hz).mono (fun _ hw => L.formula hw)
  have hval : L.spectrum.complexSeries (z^2) = 0 := (L.regular_iff hr).mp hz
  rw [heq.deriv_eq]
  change deriv (prefactor * (L.spectrum.complexSeries ∘ (fun w : ℂ => w^2))) z ≠ 0
  rw [hf.deriv]
  simp [hval, prefactor_ne hr, hr.1, hd.ne']

end Representation
end BooleanMixing
