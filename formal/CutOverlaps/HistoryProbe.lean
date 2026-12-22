import CutOverlaps.HistoryBands

/-! Analytic tests on one deterministic pair of paths. No reference
measure, symbol filtration or combinatorial estimate is an input. -/
noncomputable section
open Set MobiusOverlaps.Cuts HolomorphicOverlaps HolomorphicOverlaps.History
  AnalyticOverlaps.Guard
open scoped Classical
namespace CutOverlaps.History
open Components Slots

variable {A : Type*} {U : Type} {k ℓ n s l m : ℕ} {Ω O : Set ℂ}
  {φ : A → ℂ → ℂ} {η B T δ : ℝ} {x y : Path A}

structure Probe (Ω O : Set ℂ) (φ : A → ℂ → ℂ) (η B T δ : ℝ)
    (n s l ℓ : ℕ) (x y : Path A) (R : ℕ → ℂ → ℂ) : Prop where
  initial : ∀ z ∈ closure Ω, R 0 z = z
  state : ∀ d, Allowed n s l d → State O (R d) δ
  equation : ∀ b d, Allowed n s l b → Allowed n s l (b+d) → ∀ z ∈ closure Ω,
    R b (AnalyticOverlaps.Field.word φ (letters x b d) z) =
      AnalyticOverlaps.Field.word φ (letters y b d) (R (b+d) z)
  motion : ∀ b, Eligible n s l ℓ b → ∃ z ∈ closure Ω,
    tolerance (η*(B^b*T)) < ‖R (b+ℓ) z - z‖
  terminal : ∀ z ∈ closure Ω, ‖R (spanLength n s (l+2)) z - z‖ ≤
    tolerance (2*(B^spanLength n s (l+2)*T))

variable {R : ℕ → ℂ → ℂ} {t : Timing k ℓ m} {p : Prescribed A t}

theorem Probe.run (h : Probe Ω O φ η B T δ n s l ℓ x y R)
    (c : Coding A U ℓ) (w : Rows U k)
    (track : Tracks n s l t)
    (guards : ∀ i < l+1, block (i*s+n) (s-n) x = block (i*s+n) (s-n) y)
    (fixed : ∀ i ≤ k, p.left i = (prescribed t x y).left i ∧
      p.right i = (prescribed t x y).right i)
    (decode : ∀ i : Fin k, c.decode (w i) = letters x (t.start i.val) ℓ) :
    Run Ω O φ c t p η B T δ w (R ∘ t.atStep) := by
  refine ⟨?_,fun j hj => h.state _ (track.allowed j hj),?_,?_,?_,?_⟩
  · simpa only [Function.comp_apply,Timing.initial] using h.initial
  · intro i hi z hz
    have prev := t.before hi
    have eq : t.previous i + t.duration (2*i) = t.start i := by
      rw [Timing.even_duration]
      omega
    have left : Allowed n s l (t.previous i) := by
      simpa only [Timing.even_step] using track.allowed (2*i) (by omega)
    have right : Allowed n s l (t.previous i+t.duration (2*i)) := by
      rw [eq]
      simpa only [Timing.odd_step] using track.allowed (2*i+1) (by omega)
    have step := h.equation _ _ left right z hz
    rw [eq] at step
    rw [Function.comp_apply,Function.comp_apply, Timing.even_step,Timing.odd_step,
      (fixed i hi).1,(fixed i hi).2]
    exact step
  · intro i z hz
    have sel := track.eligible i
    have step := h.equation _ _ sel.left sel.right z hz
    have eq : letters y (t.start i.val) ℓ = letters x (t.start i.val) ℓ := by
      rw [letters,letters,sel.common guards]
    rw [eq] at step
    simp only [Function.comp_apply, Timing.odd_step, Timing.end_step, Coding.map, decode]
    exact step
  · intro i
    simp only [Function.comp_apply,Timing.end_step]
    exact h.motion _ (track.eligible i)
  · simpa only [Function.comp_apply,Timing.terminal,track.length] using h.terminal

end CutOverlaps.History
