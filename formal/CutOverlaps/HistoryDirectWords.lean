import CutOverlaps.HistoryDirectStep
import CutOverlaps.HistoryDirectAction

/-! Word charts are unnormalized. The pullback at a letter is
the image of the previous span, in reverse spelling order. -/

noncomputable section
open Set Filter Topology RealMultipliers
open scoped Classical
namespace CutOverlaps.History.Direct
open AnalyticField Sets

variable {A : Type*} {f : A → ℂ → ℂ} {Ω K I V : Set ℂ} {q x : ℂ}
    {w : List A} {n s d : ℕ} {F : OpenFamily Ω f} {D : ℝ} {i : A}


def wordChart (F : OpenFamily Ω f) (w : List A) : MarkerChart Ω where
  C := RealMultipliers.word f w
  L := Function.invFunOn (RealMultipliers.word f w) Ω
  analytic := F.hol w
  invAnalytic := by
    intro x hx
    have c := OpenFamily.chart F.op (F.hol w) (Sets.injective_word F w)
    exact c.inv _ (c.forward hx)
  leftGerm := by
    intro x hx
    have c := OpenFamily.chart F.op (F.hol w) (Sets.injective_word F w)
    exact (F.op.eventually_mem hx).mono (fun _ hz => c.left hz)

def restrict (h : MarkerChart Ω) (sub : I ⊆ Ω) : MarkerChart I :=
  ⟨h.C,h.L,fun x hx => h.analytic x (sub hx),fun x hx => h.invAnalytic x (sub hx),
    fun x hx => h.leftGerm x (sub hx)⟩

def columns (h : MarkerChart Ω) (d : ℕ) (j : Fin (d+1)) : AnalyticField Ω :=
  ofAnalytic (fun x => h.C x ^ j.val / deriv h.C x)
    (fun x hx => ((h.analytic x hx).pow _).div (h.analytic x hx).deriv (h.regular hx))

def plane (h : MarkerChart Ω) (d : ℕ) :=
  Submodule.span ℂ (range (columns h d))

theorem frame (h : MarkerChart Ω) (d : ℕ) : ChartFrame (fields Ω) h (columns h d) :=
  fun _ _ => rfl

theorem visit (F : OpenFamily Ω f) (inf : Ω.Infinite) (d : ℕ) (w : List A) :
    plane (wordChart F w.reverse) d =
      Markers.visit (K := ℂ) (V := AnalyticField Ω) (action F) (plane (wordChart F []) d) w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [Markers.visit,←ih]
    refine chartFrame_step inf F.op.uniqueDiffOn (pull F) i (F.letter i).maps
      (F.regular i) (frame _ _) (frame _ _) (a := 1) (b := 0) ?_
    intro x _
    simp only [wordChart,one_mul,add_zero,List.reverse_cons,word_append]
    rfl

theorem fixed_span (F : OpenFamily Ω f) (inf : Ω.Infinite)
    (l : LinearLetter Ω f D i q) (d : ℕ) :
    (plane (wordChart F []) d).map (action F i) = plane (wordChart F []) d := by
  symm
  refine chartFrame_step inf F.op.uniqueDiffOn (pull F) i (F.letter i).maps
    (F.regular i) (frame _ _) (frame _ _) (a := q⁻¹) (b := 0) ?_
  intro x hx
  change x = q⁻¹ * f i x + 0
  rw [l.rule x hx,inv_mul_cancel_left₀ (norm_pos_iff.mp l.pos),add_zero]


end CutOverlaps.History.Direct
