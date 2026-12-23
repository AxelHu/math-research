import CutOverlaps.HistorySetsControl
import CutOverlaps.HistorySetsDetection

/-! Disjoint alternatives at one fixed length. The alternative
may depend on the original block but not on the surrounding word. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

variable {L d k : ℕ} {u v z : Function.End Ω}

def Apart (K : Set ℂ) (u v : Function.End Ω) :=
  ∀ x ∈ K, ∀ y ∈ K, act u x ≠ act v y

namespace Core
variable (c : Core F K)
include c

omit [Nonempty A] in
theorem disjoint_blocks :
    ∀ᶠ d : ℕ in atTop, ∀ u ∈ level F d, ∃ v ∈ level F d, Apart K u v := by
  obtain ⟨x,hx⟩ := c.live
  obtain ⟨i,ne⟩ := F.moves x (c.sub hx)
  let y := f i x
  have hy := c.forward i hx
  have gap : 0 < dist x y := dist_pos.mpr (Ne.symm ne)
  obtain ⟨e,small,close⟩ := diameter F
  filter_upwards [small.eventually (gt_mem_nhds (div_pos gap (by norm_num : (0:ℝ)<3))),
    eventually_gt_atTop 0] with d tiny pos
  intro u hu
  obtain ⟨a,ha,x₀,ax,ex⟩ := c.preimage d hx
  obtain ⟨b,hb,y₀,by₀,ey⟩ := c.preimage d hy
  by_cases first : Apart K u a
  · exact ⟨a,ha,first⟩
  unfold Apart at first
  push Not at first
  obtain ⟨x₁,hx₁,x₂,hx₂,e₁⟩ := first
  refine ⟨b,hb,?_⟩
  intro y₁ hy₁ y₂ hy₂ e₂
  have one := close d pos a ha _ (c.sub ax) _ (c.sub hx₂)
  have two := close d pos u hu _ (c.sub hx₁) _ (c.sub hy₁)
  have three := close d pos b hb _ (c.sub hy₂) _ (c.sub by₀)
  rw [ex,←e₁] at one
  rw [←e₂,ey] at three
  have chain := dist_triangle x (act u x₁) (f i x)
  have last := dist_triangle (act u x₁) (act u y₁) (f i x)
  change e d < dist x (f i x) / 3 at tiny
  linarith only [one,two,three,chain,last,tiny]

end Core

end CutOverlaps.History.Sets
