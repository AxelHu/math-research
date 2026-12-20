import SliceOscillations.Certified.Lattice

/-! Integer endpoint checks for the two increasing branches of the signed projective transformation. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Certified.Image

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches Strips

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Lattice Chart

def frontOK (l h u w : ℤ) : Bool :=
  decide (u*(117*den-44*l) ≤ den*(44*den+117*l) ∧
    den*(44*den+117*h) ≤ w*(117*den-44*h))

def sideOK (l h u w : ℤ) : Bool :=
  decide (0 ≤ l ∧ u*(44*den+117*l) ≤ den*(44*l-117*den) ∧
    den*(44*h-117*den) ≤ w*(44*den+117*h))

def inside (l h : ℤ) : Bool := decide (-den ≤ l ∧ h ≤ den)

theorem bounded {l h : ℤ} {t : ℝ} (p : inside l h) (b : t ∈ Icc (scaled l) (scaled h)) :
    |t| ≤ 1 := by
  obtain ⟨a,c⟩ := of_decide_eq_true p
  rw [abs_le,← Lattice.left,← Lattice.right]
  exact ⟨(Lattice.monotone a).trans b.1,b.2.trans (Lattice.monotone c)⟩

theorem increasing {x y : ℝ} (h : x ≤ y) (p : y ≤ 1) : front x ≤ front y := by
  rw [front,front,div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem increasing_side {x y : ℝ} (h : x ≤ y) (p : 0 ≤ x) : side x ≤ side y := by
  rw [side,side,div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

variable {l h u w : ℤ} {v : Circle} {t : ℝ}

theorem direct (p : inside l h) (f : frontOK l h u w) (b : t ∈ Icc (scaled l) (scaled h)) :
    front t ∈ Icc (scaled u) (scaled w) := by
  obtain ⟨a,c⟩ := of_decide_eq_true f
  have g : (u:ℝ)*(117*(den:ℝ)-44*l) ≤ (den:ℝ)*(44*(den:ℝ)+117*l) := by exact_mod_cast a
  have k : (den:ℝ)*(44*(den:ℝ)+117*h) ≤ (w:ℝ)*(117*(den:ℝ)-44*h) := by exact_mod_cast c
  have s : scaled h ≤ 1 := (Lattice.monotone (of_decide_eq_true p).2).trans_eq Lattice.right
  obtain ⟨x,y⟩ := b
  constructor
  · refine le_trans ?_ (increasing x (y.trans s))
    rw [front,le_div_iff₀ (by linarith)]
    norm_num [scaled,den] at g ⊢
    linarith
  refine (increasing y s).trans ?_
  rw [front,div_le_iff₀ (by linarith)]
  norm_num [scaled,den] at k ⊢
  linarith

theorem across (f : sideOK l h u w) (b : t ∈ Icc (scaled l) (scaled h)) :
    side t ∈ Icc (scaled u) (scaled w) ∧ 0 < 44+117*t := by
  obtain ⟨i,a,c⟩ := of_decide_eq_true f
  have g : (u:ℝ)*(44*(den:ℝ)+117*l) ≤ (den:ℝ)*(44*l-117*(den:ℝ)) := by exact_mod_cast a
  have k : (den:ℝ)*(44*h-117*(den:ℝ)) ≤ (w:ℝ)*(44*(den:ℝ)+117*h) := by exact_mod_cast c
  have s : 0 ≤ scaled l := div_nonneg (by exact_mod_cast i) (by norm_num [den])
  obtain ⟨x,y⟩ := b
  refine ⟨⟨?_,?_⟩,by linarith⟩
  · refine le_trans ?_ (increasing_side x s)
    rw [side,le_div_iff₀ (by linarith)]
    norm_num [scaled,den] at g ⊢
    linarith
  refine (increasing_side y (s.trans x)).trans ?_
  rw [side,div_le_iff₀ (by linarith)]
  norm_num [scaled,den] at k ⊢
  linarith

theorem next (p : inside l h) (f : frontOK l h u w || sideOK l h u w)
    (b : t ∈ Icc (scaled l) (scaled h)) (a : coordinate v t) :
    ∃ z, z ∈ Icc (scaled u) (scaled w) ∧ coordinate (v * spin 1) z := by
  rw [Bool.or_eq_true] at f
  rcases f with j|j
  · exact ⟨front t,direct p j b,front_step a (by linarith [(abs_le.mp (bounded p b)).2])⟩
  obtain ⟨d,m⟩ := across j b
  exact ⟨side t,d,side_step a m⟩

end SliceOscillations.Certified.Image
