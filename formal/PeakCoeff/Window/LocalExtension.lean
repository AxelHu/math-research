import PeakCoeff.Window.Crossing

/-! Turn a local identity on one inverse branch into a global
inequality by successively replacing a preimage in its own fibre. -/

noncomputable section
namespace PeakWindow
open PeakDigits Real Set

def mean (s : ℕ) (δ : ℝ) := cos (contact s)*cos δ

def level (s : ℕ) (δ : ℝ) (V : ℝ → ℝ) (x : ℝ) :=
  mean s δ + V ((s:ℝ)*x+π)

def loss (s : ℕ) (δ : ℝ) (V : ℝ → ℝ) (x : ℝ) :=
  level s δ V x - candidate δ V x

structure Branch (s : ℕ) (δ : ℝ) (V : ℝ → ℝ) : Prop where
  phase : δ ∈ Icc 0 (π/4)
  lip : SmallLip s V
  periodic : Function.Periodic V (2*π)
  equality : ∀ x∈arc s, candidate δ V x=level s δ V x

namespace Branch
variable {s : ℕ} {δ : ℝ} {V : ℝ → ℝ} (h : Branch s δ V)
include h

theorem interior_zero {x : ℝ} (hx : x∈arc s) : loss s δ V x = 0 :=
  sub_eq_zero.mpr (h.equality x hx).symm

variable (hs : 3≤s)
include hs

theorem level_repeat : Function.Periodic (level s δ V) (2*edge s) := by
  intro x
  unfold level
  rw [show (s:ℝ)*(x+2*edge s)+π=(s*x+π)+2*π by linarith only [edge_eq hs],h.periodic]

theorem tie : difference s δ V (δ+middle s)=0 := by
  have hl : left s≤contact s := (left_lt hs).le.trans
    ((neg_nonpos.mpr (contact_pos s).le).trans (contact_pos s).le)
  rw [difference,show δ+middle s-δ-edge s=left s by unfold middle left; ring,
    show δ+middle s-δ+edge s=contact s by unfold middle; ring,
    h.equality _ ⟨le_rfl,hl⟩,h.equality _ ⟨hl,le_rfl⟩]
  have he := h.level_repeat hs (left s)
  rw [show left s + 2*edge s = contact s by unfold left; ring] at he
  exact sub_eq_zero.mpr he.symm

theorem tie_range : δ+middle s∈Icc (-(π/4)) (π/4) := by
  constructor <;> linarith [h.phase.1,h.phase.2,middle_range hs,middle_neg hs]

theorem right_step {z : ℝ} (hz : contact s<z) (hm : z+δ≤π) :
    loss s δ V (z-2*edge s) < loss s δ V z := by
  have hc := (cross hs h.lip (h.tie_range hs) (h.tie hs)).1 (z+δ-edge s)
    (by unfold middle; linarith) (by linarith)
  rw [difference,show z+δ-edge s-δ-edge s=z-2*edge s by ring,
    show z+δ-edge s-δ+edge s=z by ring] at hc
  have he := h.level_repeat hs (z-2*edge s)
  rw [sub_add_cancel] at he
  rw [loss,loss,he]
  linarith

theorem left_step {z : ℝ} (hz : z<left s) (hm : -π≤z+δ) :
    loss s δ V (z+2*edge s) < loss s δ V z := by
  have hc := (cross hs h.lip (h.tie_range hs) (h.tie hs)).2 (z+δ+edge s)
    (by linarith) (by unfold middle; unfold left at hz; linarith)
  rw [difference,show z+δ+edge s-δ-edge s=z by ring,
    show z+δ+edge s-δ+edge s=z+2*edge s by ring] at hc
  rw [loss,loss,h.level_repeat hs]
  linarith

end Branch
end PeakWindow
