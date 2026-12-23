import CutOverlaps.HistorySetsChart

/-! Only the derivative extrema of the fixed chart on the compact
attractor enter the scale loss. They do not accumulate with length. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}



variable {U : Set ℂ} {g : A → ℂ → ℂ} {h k : ℂ → ℂ} {s D : ℝ}
    {F : OpenFamily Ω f} {G : OpenFamily U g}

namespace Change
variable (C : Change F G h k)
include C

theorem word (w : List A) (hx : x ∈ Ω) :
    RealMultipliers.word g w (h x) = h (RealMultipliers.word f w x) := by
  rw [←read_word F _ hx,←read_word G _ (C.forward hx),←C.move_read,C.action _ hx]

theorem pull_real (real : AllReal U g) : AllReal Ω f := by
  intro w hw z hz fixed
  have key := C.toChart.transport_deriv (F.hol w) (F.maps w) (fun _ hx => C.word w hx) hz
  rw [fixed,mul_comm (deriv h z)] at key
  rw [←mul_right_cancel₀ (C.toChart.nonzero hz) key]
  exact real w hw _ (C.forward hz) (by rw [C.word w hz,fixed])

theorem shape (geo : Shape Ω f D) : Shape U g D := by
  rcases geo with ⟨rfl,axis⟩ | ⟨rfl,plane⟩
  · exact Or.inl ⟨rfl,C.reverse.toChart.pull_invariant (fun i => (G.letter i).maps)
      C.reverse.letters axis⟩
  exact Or.inr ⟨rfl,fun yes => plane (C.pull_real yes)⟩

variable [Fintype A]

theorem slopes (ha : a ∈ level F n) (hx : x ∈ Ω) :
    slope (C.move a) (h x) * ‖deriv h x‖ = ‖deriv h (act a x)‖ * slope a x := by
  unfold slope
  rw [←norm_mul,←norm_mul,C.toChart.transport_deriv (hol F ha) (into a)
    (fun _ hy => C.action a hy) hx]

theorem scales (c : Core F K) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, ∀ a ∈ level F n, scale (h '' K) (C.move a) ≤ B * scale K a := by
  have cont := (C.hol.deriv.continuousOn.mono c.sub).norm
  obtain ⟨x,hx,low⟩ := c.compact.exists_isMinOn c.live cont
  obtain ⟨y,hy,high⟩ := c.compact.exists_isMaxOn c.live cont
  have pos : 0 < ‖deriv h x‖ := norm_pos_iff.mpr (C.toChart.nonzero (c.sub hx))
  refine ⟨‖deriv h y‖ / ‖deriv h x‖, div_pos
    (norm_pos_iff.mpr (C.toChart.nonzero (c.sub hy))) pos,fun n a ha => ?_⟩
  apply (C.image c).scale_le (C.in_level ha)
  rintro _ ⟨z,hz,rfl⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ pos]
  calc
    _ ≤ slope (C.move a) (h z) * ‖deriv h z‖ :=
      mul_le_mul_of_nonneg_left (low hz) (norm_nonneg _)
    _ = _ := C.slopes ha (c.sub hz)
    _ ≤ _ := mul_le_mul (high (c.maps ha hz)) (c.slope_le ha hz) (norm_nonneg _) (norm_nonneg _)

end Change

end CutOverlaps.History.Sets
