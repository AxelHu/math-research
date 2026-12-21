import CutOverlaps.SampledEntropy

noncomputable section

/-! A test position reads the common ordered list
of multipliers and expensive levels, and just one
coarse absolute cell of its own observation. -/

open Finset MeasureTheory
open scoped Classical
namespace CutOverlaps.Dictionary
open Transfer

variable {E L K : Type*} [Fintype K] {m : ℕ}

structure View (w : Frames E L K m) where
  relative : Fin m → E → Space K
  level : (Fin m → L) → Fin m → ℕ
  scale : (Fin m → L) → Fin m → ℝ
  act : (Fin m → L) → Fin m → Space K → Space K
  between : ∀ u i, 1 ≤ (2:ℝ)^level u i*scale u i ∧ (2:ℝ)^level u i*scale u i ≤ 2
  similarity : ∀ u i x y, dist (act u i x) (act u i y) = scale u i * dist x y
  agree : ∀ u i z, act u i (relative i z) = w.absolute u i z

namespace Frames

variable (w : Frames E L K m) (p : Fin m → Law E) (η : ℝ) (n : ℕ)

def common (x : Samples p) := (w.marks p x,w.expensive p η n x)

def terminal (i : Fin m) (x : Samples p) :=
  (Reference.grid (fun _ : K => (0:Fin 3))).cell (w.start (w.marks p x) i)
    (w.field p x i (Rectangle.value p i x))

def data (i : Fin m) := (label (w.common p η n)).pair (label (w.terminal p i))

def ready (i : Fin m) := ∀ x, Reference.resolved (p i) (w.mark i) (w.field p x i)
  (w.stop (w.marks p x))

theorem marks_eq (i : Fin m) {x y : Samples p} (h : y ∈ (w.data p η n i).atPoint x) :
    w.marks p y = w.marks p x := (Prod.mk.inj h.1).1

theorem expensive_eq (i : Fin m) {x y : Samples p} (h : y ∈ (w.data p η n i).atPoint x) :
    w.expensive p η n y = w.expensive p η n x := (Prod.mk.inj h.1).2

theorem terminal_eq (i : Fin m) {x y : Samples p} (h : y ∈ (w.data p η n i).atPoint x) :
    w.terminal p i y = w.terminal p i x := h.2

def marked (l : ℕ) (x : Samples p) :=
  Transfer.absolute (Transfer.width K) l (w.expensive p η n x)

theorem small (l : ℕ) (x : Samples p) :
    (w.marked p η n l x).card ≤ (w.expensive p η n x).card * (l+Transfer.width K+1) :=
  Transfer.size _ _ _

end Frames
end CutOverlaps.Dictionary

/-! Sample according to the actual law inside the
observed data. The mask and its translation are fixed
there. Word labels can be read by any deterministic map. -/

open Finset MeasureTheory
open scoped Classical
namespace CutOverlaps.Dictionary.View
open Transfer

variable {E L K : Type*} [Fintype K] {m : ℕ}
    {w : Frames E L K m} (v : View w) (p : Fin m → Law E)
    (η : ℝ) (n : ℕ) (P : Measure (Samples p)) [IsProbabilityMeasure P]

def index (i : Fin m) (x : Samples p) := v.level (w.marks p x) i

def mask (l : ℕ) (i : Fin m) (x : Samples p) :=
  translated (w.marked p η n l x) (v.index p i x)

def value (i : Fin m) (x : Samples p) := v.relative i (Rectangle.value p i x)

def draw (i : Fin m) :=
  Kernel.draw (w.data p η n i) P (v.value p i)

def tail (l : ℕ) (i : Fin m) (x : Samples p) :=
  (Odds.loss K).gauge.tail (v.draw p η n P i x) (v.mask p η n l i x)

theorem visible (l : ℕ) (i : Fin m) :
    Kernel.reads (w.data p η n i) (v.mask p η n l i) := by
  intro x y h
  simp only [mask,index,Frames.marked,w.expensive_eq p η n i h,w.marks_eq p η n i h]

theorem posterior {A : Type*} (W : E → A) (l : ℕ) (i : Fin m) :
    Posterior P (fun x => W (Rectangle.value p i x)) (v.mask p η n l i)
      (Kernel.draw (w.data p η n i) P (fun x => W (Rectangle.value p i x))) :=
  Kernel.posterior _ _ _ (v.visible p η n l i)

theorem reward (i : Fin m) :
    (∫ x, (v.draw p η n P i x).information ∂P) =
      Cells.entropy P Set.univ (label (v.value p i)) (w.data p η n i) :=
  Kernel.expected _ _ _

theorem absolute (i : Fin m) (x y : Samples p) :
    v.act (w.marks p x) i (v.value p i y) = w.field p x i (Rectangle.value p i y) :=
  v.agree _ _ _

end CutOverlaps.Dictionary.View
