import EntropyIncrements.Variance.Replica
import EntropyIncrements.Variance.ScoreLimit
import EntropyIncrements.ProductPower

/-!
# Separate convolution decompositions of one law

A factor uses two independent, countably supported labels. The true
coordinate supplies the retained variable and the false coordinate the
independent remainder. A family of factors need not share any labels.
-/

noncomputable section
open Finset Filter Real
open scoped Topology

namespace EntropyIncrements.Gauss.Factors

universe u v

structure Factor (G : Type v) where
  Ω : Bool → Type u
  w : ∀ i, Ω i → ℝ
  X : ∀ i, Ω i → G
  pos : ∀ i x, 0 < w i x
  total : ∀ i, HasSum (w i) 1
  finite : ∀ i, Summable (fun x => w i x * (-log (w i x)))

def kept : Finset Bool := {true}

namespace Factor

variable {G : Type v} (F : Factor.{u} G)

abbrev Label := ∀ i, F.Ω i

def law : Law F.Label where
  p := weight F.w
  pos := weight_pos F.pos
  total := weight_hasSum F.pos F.total
  finite := weight_entropy_summable F.pos F.total F.finite

def swap (z : F.Label × F.Label) : F.Label := kept.piecewise z.1 z.2

theorem admissible : F.law.Admissible F.swap := by
  intro z
  change weight F.w z.1 * weight F.w z.2 ≤ weight F.w (kept.piecewise z.1 z.2)
  rw [← weight_piecewise_mul F.w kept z.1 z.2]
  exact mul_le_of_le_one_right (weight_pos F.pos _).le (F.law.le_one _)

def terminal : Prop := ∀ a b, F.X false a = F.X false b

def stage (i : Bool) : Exhaustion (F.Ω i) :=
  let h := mass_exhaustion (F.pos i) (F.total i)
  ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1,h.choose_spec.2.2⟩

abbrev cuts (i : Bool) := (F.stage i).cells

def rectangles : Exhaustion F.Label where
  cells := box F.cuts
  present := box_nonempty (fun i => (F.stage i).present)
  mono := box_mono (fun i => (F.stage i).mono)
  covers := box_cover (fun i => (F.stage i).mono) (fun i => (F.stage i).covers)

theorem swap_mem (n : ℕ) (z : F.Label × F.Label) (h : z ∈ F.rectangles.copies.cells n) :
    F.swap z ∈ F.rectangles.cells n := by
  have h₁ : z.1 ∈ box F.cuts n := (mem_product.mp h).1
  have h₂ : z.2 ∈ box F.cuts n := (mem_product.mp h).2
  refine Fintype.mem_piFinset.mpr (fun i => ?_)
  by_cases hi : i ∈ kept
  · rw [swap,piecewise_eq_of_mem _ _ _ hi]
    exact Fintype.mem_piFinset.mp h₁ i
  · rw [swap,piecewise_eq_of_notMem _ _ _ hi]
    exact Fintype.mem_piFinset.mp h₂ i

variable [AddCommGroup G]

def Y (a : F.Label) := ∑ i, F.X i (a i)

def H := subsetEntropy F.w F.X univ

def L := subsetEntropy F.w F.X kept

def same (D : Factor.{u} G) := F.law.Same D.law F.Y D.Y

def gain (f : G → ℝ) := F.law.projected F.swap (f ∘ F.Y)

def spread (f : G → ℝ) := F.law.variance (f ∘ F.Y)

theorem swap_output (a b : F.Label) :
    F.Y (F.swap (a,b)) = F.X true (a true) + F.X false (b false) := by
  simp [Y, swap, kept]

end Factor

variable {J : Type*} [Fintype J] {G : Type v} [AddCommGroup G]

/-- A common output law and a variance bound for bounded tests only. -/
structure Criterion (F : J → Factor.{u} G) (j₀ : J) (w : J → ℝ) : Prop where
  weights : ∀ j, 0 ≤ w j
  common : ∀ j, (F j).same (F j₀)
  bound : ∀ f : G → ℝ, Bounded f →
    (∑ j, w j * (F j).gain f) ≤ (F j₀).spread f

end EntropyIncrements.Gauss.Factors
