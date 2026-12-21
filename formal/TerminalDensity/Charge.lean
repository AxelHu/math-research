import TerminalDensity.Joint

/-! The two charges in a block use disjoint parts of a single
initial interval of the shift density. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity

theorem flat {f : ℝ → ℝ} (hf : Profile f) {a b c : ℝ} (hab : a ≤ b)
    (h : ∀ᵐ x : ℝ, x ∈ Ioo a b → f x = c) :
    prim f b - prim f a = (b - a) * c := by
  have hi : IntervalIntegrable (fun _ => c) volume a b := intervalIntegrable_const
  have h1 : (∫ x in a..b, f x) ≤ ∫ _ in a..b, c :=
    mono_interval hab (hf.ii a b) hi (h.mono fun _ hx hx' => (hx hx').le)
  have h2 : (∫ _ in a..b, c) ≤ ∫ x in a..b, f x :=
    mono_interval hab hi (hf.ii a b) (h.mono fun _ hx hx' => (hx hx').ge)
  rw [hf.diff, le_antisymm h1 h2, intervalIntegral.integral_const, smul_eq_mul]

namespace Row
variable {A G w : ℝ → ℝ} {b ρ : ℝ} (r : Row A G w b ρ)
include r

theorem no_input {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ b)
    (h : EmptyOn (incoming A G w b) x y) : prim A y = prim A x := by
  have h0 : ∀ᵐ t : ℝ, t ∈ Ioo x y → A t = 0 :=
    r.input_ae.mono fun t ht hxy => ht ⟨hx.trans hxy.1.le, hxy.2.le.trans hy⟩ (h t hxy)
  exact sub_eq_zero.mp ((flat r.input hxy h0).trans (mul_zero _))

theorem no_output {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ b)
    (h : EmptyOn (outgoing A G w b) x y) : prim G y - prim G x = y - x := by
  have h1 : ∀ᵐ t : ℝ, t ∈ Ioo x y → G t = 1 :=
    r.output_ae.mono fun t ht hxy => ht ⟨hx.trans hxy.1.le, hxy.2.le.trans hy⟩ (h t hxy)
  exact (flat r.output hxy h1).trans (mul_one _)

theorem block_charge {a l y t : ℝ}
    (h : Block (outgoing A G w b) (incoming A G w b) a l y t) :
    l - a + prim w (t - l) ≤ prim G t - prim G a - (prim A t - prim A a) := by
  have ha := (r.out_range h.start).1
  have hl := ha.trans h.al
  have hy := hl.trans h.ly
  have ht := (r.out_range h.finish).2
  have hyb := h.yt.trans ht
  have h0 := r.no_input ha h.al (h.ly.trans hyb) h.left
  have h1 := r.no_output ha (h.al.trans h.ly) hyb h.middle
  have h2 := r.no_input hy h.yt ht h.right
  have hf := r.forward h.input hy h.yt ht
  have hr : prim w (y - l) ≤ y - l - (prim A y - prim A l) := by
    rcases h.ly.eq_or_lt with he | he
    · rw [he, sub_self, prim_zero, sub_self, sub_zero]
    · have hr := r.reverse h.output (hl.trans_lt he) hl h.ly hyb
      rwa [sub_self, prim_zero, sub_zero] at hr
  linarith

theorem block_paid {a l y t : ℝ}
    (h : Block (outgoing A G w b) (incoming A G w b) a l y t) :
    ρ * (t - a) ≤ prim G t - prim G a - (prim A t - prim A a) := by
  have hl := (in_range h.input).1
  have ht := (r.out_range h.finish).2
  have hf := r.first (t - l)
    ⟨sub_nonneg.mpr (h.ly.trans h.yt), (sub_le_self _ hl).trans ht⟩
  have ha := mul_le_mul_of_nonneg_right r.total (sub_nonneg.mpr h.al)
  linarith [r.block_charge h]

end Row
end TerminalDensity
