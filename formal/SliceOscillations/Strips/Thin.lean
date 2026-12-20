import SliceOscillations.Strips.Rows
import SliceOscillations.Strips.Fold

/-! At most four rows can be occupied throughout either light interval.
The argument checks only specific row differences, with outward rational
bounds on the full intervals. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Strips.Thin

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Pigeon

variable {S : Finset ℕ} {t w : ℝ}

theorem reject (a : Rows.Allowed S t w) (k : ℕ) (m : ℤ)
    (l : (m:ℝ)+w < t*k) (r : t*k+w < (m:ℝ)+1) : ¬Gap S k :=
  fun h => Rows.between (a k h) l r

theorem gap {i j : ℕ} (a : i ∈ S) (b : j ∈ S) (p : i < j) : Gap S (j-i) :=
  ⟨i,a,j,b,Nat.add_sub_of_le p.le⟩

theorem axis (r : Pigeon.Rows S) (a : Rows.Allowed S t w) (p : w ≤ 4/25)
    (m : t ∈ Icc (353/1000) (2/5)) : S.card ≤ 4 := by
  obtain ⟨l,u⟩ := m
  have n1 := reject a 1 0 (by norm_num;linarith) (by norm_num;linarith)
  have n2 := reject a 2 0 (by norm_num;linarith) (by norm_num;linarith)
  have n12 := reject a 12 4 (by norm_num;linarith) (by norm_num;linarith)
  have apart {i j : ℕ} (h : i ∈ S) (g : j ∈ S) (b : i < j) : i+3 ≤ j := by
    have e : j-i ≠ 1 := fun w => n1 (w ▸ gap h g b)
    have f : j-i ≠ 2 := fun w => n2 (w ▸ gap h g b)
    omega
  by_contra! h
  obtain ⟨i,b,j,c,k,d,l,e,m,f,g,u,v,q,s⟩ := five r h
  have z : m-i = 12 := by
    have a1 := apart b c g
    have a2 := apart c d u
    have a3 := apart d e v
    have a4 := apart e f q
    omega
  exact n12 (z ▸ gap b f (by omega))

theorem diagonal (r : Pigeon.Rows S) (a : Rows.Allowed S t w) (p : w ≤ 4/25)
    (m : t ∈ Icc (87/200) (59/125)) : S.card ≤ 4 := by
  obtain ⟨l,u⟩ := m
  have n1 := reject a 1 0 (by norm_num;linarith) (by norm_num;linarith)
  have n3 := reject a 3 1 (by norm_num;linarith) (by norm_num;linarith)
  have n5 := reject a 5 2 (by norm_num;linarith) (by norm_num;linarith)
  have n8 := reject a 8 3 (by norm_num;linarith) (by norm_num;linarith)
  have n10 := reject a 10 4 (by norm_num;linarith) (by norm_num;linarith)
  have n12 := reject a 12 5 (by norm_num;linarith) (by norm_num;linarith)
  have apart {i j : ℕ} (h : i ∈ S) (g : j ∈ S) (b : i < j) :
      i+2 ≤ j ∧ (i+7 ≤ j ∨ (j-i)%2 = 0) := by
    have e : j-i ≠ 1 := fun w => n1 (w ▸ gap h g b)
    have f : j-i ≠ 3 := fun w => n3 (w ▸ gap h g b)
    have k : j-i ≠ 5 := fun w => n5 (w ▸ gap h g b)
    omega
  by_contra! h
  obtain ⟨i,b,j,c,k,d,l,e,m,f,g,u,v,q,s⟩ := five r h
  have t := gap b f (by omega)
  have z : m-i = 8 ∨ m-i = 10 ∨ m-i = 12 := by
    have a1 := apart b c g
    have a2 := apart c d u
    have a3 := apart d e v
    have a4 := apart e f q
    omega
  rcases z with a|a|a
  · exact n8 (a ▸ t)
  · exact n10 (a ▸ t)
  exact n12 (a ▸ t)

theorem cap {v : Circle} (u : Fold.light (Scale.slope v)) : Children.Cap v 4 := by
  intro y
  rw [← Rows.card]
  rcases u with a|a
  · exact axis (Rows.rows _ _) (Rows.allowed _ _) (Scale.half (a.2.trans (by norm_num))) a
  exact diagonal (Rows.rows _ _) (Rows.allowed _ _) (Scale.half (a.2.trans (by norm_num))) a

end SliceOscillations.Strips.Thin
