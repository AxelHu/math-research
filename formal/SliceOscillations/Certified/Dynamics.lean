import SliceOscillations.Certified.Tree

/-! Soundness of the integer table. At a cut either incident entry may be used and its selected successor must carry the next inequality. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Certified.Dynamics

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches Strips

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Lattice Tree

def frame (root : Table) (v : Circle) (d : ℕ) : Prop :=
  ∃ t : ℝ, Chart.coordinate v t ∧ located root (-den) den t d

theorem start (root : Table) (v : Circle) : ∃ d : ℕ, frame root v d := by
  obtain ⟨t,m,c⟩ := Chart.exists_coordinate v
  have s : t ∈ Icc (scaled (-den)) (scaled den) := by
    rw [Lattice.left,Lattice.right]
    exact abs_le.mp m
  obtain ⟨d,q⟩ := Tree.start root s
  exact ⟨d,t,c,q⟩

def Progress (root : Table) (v : Circle) (d : ℕ) : Prop :=
  (750 ≤ d ∧ d ≤ 7500) ∧ ∃ m e : ℕ, Children.Cap v m ∧
    frame root (v * spin 1) e ∧ 4*m*d ≤ 15*e

theorem usable {root a : Table} {l h : ℤ} {t : ℝ} {v : Circle} {d : ℕ}
    (p : valid root a l h) (m : located a l h t d) (c : Chart.coordinate v t) :
    Progress root v d := by
  induction a generalizing l h with
  | fork i a b ih jh =>
    rw [Tree.valid,Bool.and_eq_true] at p
    rcases m with m|m
    · exact ih p.1 m
    exact jh p.2 m
  | leaf e =>
    rw [Tree.valid] at p
    simp only [Bool.and_eq_true] at p
    obtain ⟨⟨⟨⟨⟨⟨src,dst⟩,bd⟩,rad⟩,row⟩,rot⟩,nxt⟩ := p
    obtain ⟨u,rfl⟩ := m
    have t₀ := Image.bounded src u
    have est := Lattice.strip c t₀ u rad
    obtain ⟨z,x,a⟩ := Image.next src rot u c
    have t₁ : z ∈ Icc (scaled (-den)) (scaled den) := by
      rw [Lattice.left,Lattice.right]
      exact abs_le.mp (Image.bounded dst x)
    obtain ⟨f,q,r⟩ := Tree.next_weight nxt t₁ x
    refine ⟨of_decide_eq_true bd,e.capacity,f,?_,⟨z,a,q⟩,r⟩
    intro y
    rw [← Rows.card]
    exact Colour.cap row (Rows.rows v y) u (Signed.signed c t₀ y) est

theorem step {root : Table} {v : Circle} {d : ℕ} (p : Good root) (m : frame root v d) :
    Progress root v d := by
  obtain ⟨t,c,y⟩ := m
  exact usable p y c

end SliceOscillations.Certified.Dynamics
