import TerminalDensity.Profile

/-! The truncated addition rule on a triangle. One may extend
the shift density by zero on the negative half-line. Fubini gives
both families of sections, with no chosen values on exceptional rows. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity

def Rule (A G w : ℝ → ℝ) (b a t : ℝ) : Prop :=
  a ∈ Icc 0 b → t ∈ Icc 0 b → 0 < A a → G t < 1 → 0 < w (t - a) →
  A a + w (t - a) ≤ G t

structure Row (A G w : ℝ → ℝ) (b ρ : ℝ) : Prop where
  input : Profile A
  output : Profile G
  shifts : Profile w
  positive : 0 < b
  density : 0 < ρ
  total : ρ ≤ 1
  first : ∀ v ∈ Icc 0 b, ρ * v ≤ prim w v
  mix : ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume), Rule A G w b z.1 z.2

def incoming (A G w : ℝ → ℝ) (b : ℝ) : Set ℝ :=
  closure {a ∈ Icc 0 b | 0 < A a ∧ ∀ᵐ t : ℝ, Rule A G w b a t}

def outgoing (A G w : ℝ → ℝ) (b : ℝ) : Set ℝ :=
  insert 0 (closure {t ∈ Icc 0 b | G t < 1 ∧ ∀ᵐ a : ℝ, Rule A G w b a t})

namespace Row
variable {A G w : ℝ → ℝ} {b ρ : ℝ} (r : Row A G w b ρ)

include r
theorem sections_left : ∀ᵐ a : ℝ, ∀ᵐ t : ℝ, Rule A G w b a t :=
  Measure.ae_ae_of_ae_prod r.mix

theorem sections_right : ∀ᵐ t : ℝ, ∀ᵐ a : ℝ, Rule A G w b a t := by
  have h : ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume), Rule A G w b z.swap.1 z.swap.2 := by
    have hm : ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume).map Prod.swap, Rule A G w b z.1 z.2 := by
      rw [Measure.prod_swap]
      exact r.mix
    exact ae_of_ae_map measurable_swap.aemeasurable hm
  exact Measure.ae_ae_of_ae_prod h

theorem input_ae : ∀ᵐ a : ℝ, a ∈ Icc 0 b → a ∉ incoming A G w b → A a = 0 := by
  filter_upwards [r.sections_left] with a ha
  intro h hi
  exact le_antisymm (le_of_not_gt (fun hp => hi (subset_closure ⟨h, hp, ha⟩))) (r.input.nn a)

theorem output_ae : ∀ᵐ t : ℝ, t ∈ Icc 0 b → t ∉ outgoing A G w b → G t = 1 := by
  filter_upwards [r.sections_right] with t ht
  intro h ho
  exact le_antisymm (r.output.top t) (le_of_not_gt (fun hp =>
    ho (Or.inr (subset_closure ⟨h, hp, ht⟩))))

theorem out_range : outgoing A G w b ⊆ Icc 0 b := by
  intro x hx
  rcases hx with h0 | hrest
  · rw [show x = 0 from h0]
    exact ⟨le_rfl, r.positive.le⟩
  · exact closure_minimal (fun _ h => h.1) isClosed_Icc hrest

omit r in
theorem out_compact : IsCompact (outgoing A G w b) := by
  apply IsCompact.insert
  exact isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal (fun _ h => h.1) isClosed_Icc)

omit r in
theorem in_range : incoming A G w b ⊆ Icc 0 b :=
  closure_minimal (fun _ h => h.1) isClosed_Icc

omit r in
theorem in_compact : IsCompact (incoming A G w b) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure in_range

theorem in_zero (h : ∀ v ∈ Ioc 0 b, 0 < prim A v) : 0 ∈ incoming A G w b := by
  by_contra hn
  have hopen : IsOpen (incoming A G w b)ᶜ := isClosed_closure.isOpen_compl
  obtain ⟨l, hl, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hn))
  let u := min l b
  have hu : u ∈ Ioc 0 b := ⟨lt_min hl r.positive, min_le_right _ _⟩
  have hle : prim A u ≤ ∫ _ in (0 : ℝ)..u, (0 : ℝ) := by
    apply mono_interval hu.1.le (r.input.ii 0 u) intervalIntegrable_const
    filter_upwards [r.input_ae] with x hx
    intro hxu
    exact (hx ⟨hxu.1.le, hxu.2.le.trans hu.2⟩
      (hsub ⟨hxu.1, hxu.2.trans_le (min_le_left _ _)⟩)).le
  simp only [intervalIntegral.integral_zero] at hle
  exact (h u hu).not_ge hle

end Row
end TerminalDensity
