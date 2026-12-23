import CutOverlaps.HistoryScanBounds

/-! The real resolution identity is applied on K. The open
axis neighbourhood is used only to compute derivatives. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

namespace Frame
open Disks
local notation "W" => RealMultipliers.word φ
variable {z x y d a τ : ℂ} {E α B t ε δ R S e : ℝ} {M : ℕ}

variable [Fintype A] (g : Ground F K D I V i r)
    {P Q B₀ O U V₀ : List A} {p : ℕ}

open RealMultipliers

include g

theorem real_word (one : D = 1) (w : List A) (hx : x ∈ K) :
    (W w x).im = 0 ∧ (deriv (W w) x).im = 0 := by
  obtain ⟨E,op,sub,inside,_,stays⟩ := g.base.axis one
  obtain ⟨t,ht,rfl⟩ := sub hx
  have real (s : ℝ) (hs : s ∈ E) : (W w s).im = 0 := by
    obtain ⟨y,_,eq⟩ := invariant_word stays w (mem_image_of_mem Complex.ofReal hs)
    rw [←eq,Complex.ofReal_im]
  refine ⟨real t ht,?_⟩
  have hd := (F.hol w _ (inside (mem_image_of_mem _ ht))).differentiableAt.hasDerivAt
  have heq : (fun y : ℝ => W w y) =ᶠ[𝓝 t] fun y : ℝ => ((W w y).re : ℂ) := by
    filter_upwards [op.eventually_mem ht] with y hy
    exact (ofReal_re_of_im (real y hy)).symm
  have he := hd.comp_ofReal.unique (hd.real_of_complex.ofReal_comp.congr_of_eventuallyEq heq)
  exact (congrArg Complex.im he).trans (Complex.ofReal_im _)

theorem span (a : ℂ) (ha : D = 1 → a.im = 0) (hτ : τ ≠ 0) (real : D = 1 → τ.im = 0)
    (B₀ : List A) (hx : x ∈ K) :
    (first r (dual φ B₀ τ a x):ℂ) * tilt φ B₀ τ r x +
      (second r (dual φ B₀ τ a x):ℂ) * tilt φ B₀ τ 1 x = a := by
  have line (h : r.im = 0) : (dual φ B₀ τ a x).im = 0 := by
    have one : D = 1 := g.base.shape.elim And.left
      (fun b => (g.base.nonreal b.1 h).elim)
    rw [dual,←ofReal_re_of_im (real one),←ofReal_re_of_im (ha one),
      ←ofReal_re_of_im (real_word g one B₀ hx).2,←Complex.ofReal_mul,
      ←Complex.ofReal_div,Complex.ofReal_im]
  rw [tilt,tilt,one_mul,←mul_assoc,←add_mul,resolve line]
  exact paired g hτ _ _ (interior_subset (g.base.sub hx))

end Frame

end CutOverlaps.History.Sets.Scan
