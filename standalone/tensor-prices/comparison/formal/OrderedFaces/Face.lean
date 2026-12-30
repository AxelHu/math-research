module

public import OrderedFaces.Energy

@[expose] public section

/-!
# Uniform laws on faces of the probability simplex

The amount of a uniform law that can be split off is the number
of points in its support times their least mass.
-/

noncomputable section
namespace OrderedPhases.Power.Faces

variable {X J D : Type}

abbrev Face (X : Type) := {A : Finset X // A.Nonempty}

variable [Fintype X] [DecidableEq X]

def flat (A : Face X) : Law X where
  mass x := if x ∈ A.val then (A.val.card : ℝ)⁻¹ else 0
  nonneg x := by split <;> positivity
  total := by
    have h : (A.val.card : ℝ) ≠ 0 := by exact_mod_cast A.property.card_ne_zero
    rw [← Finset.sum_filter]
    simp [h]

def least (μ : Law X) (A : Face X) : ℝ := A.val.inf' A.property μ.mass

def share (μ : Law X) (A : Face X) : ℝ := A.val.card * least μ A

omit [DecidableEq X] in
theorem share_nonneg (μ : Law X) (A : Face X) : 0 ≤ share μ A := by
  apply mul_nonneg (Nat.cast_nonneg _)
  exact Finset.le_inf' _ _ (fun x _ => μ.nonneg x)

theorem share_eq (μ : Law X) (A : Face X) {x : X} (h : x ∈ A.val) :
    share μ A * (flat A).mass x = least μ A := by
  have hc : (A.val.card : ℝ) ≠ 0 := by exact_mod_cast A.property.card_ne_zero
  simp only [share, flat, ite_eq_left h]
  field_simp

theorem share_le (μ : Law X) (A : Face X) (x : X) :
    share μ A * (flat A).mass x ≤ μ.mass x := by
  by_cases h : x ∈ A.val
  · rw [share_eq _ _ h]
    exact Finset.inf'_le _ h
  simpa [flat, h] using μ.nonneg x

variable [Fintype J] (L : J → X → D) (μ : Law X) (q : X → Circle)

def part (A : Face X) : ℝ := share μ A * (1-value L (flat A) q)

theorem part_nonneg (A : Face X) : 0 ≤ part L μ q A :=
  mul_nonneg (share_nonneg _ _) (sub_nonneg.mpr (value_le _ _ _))

theorem part_le (A : Face X) : part L μ q A ≤ 1-value L μ q :=
  Transfer.gap μ (flat A) (share μ A) (share_nonneg _ _) (share_le μ A) L q

def total := ∑ A : Face X, part L μ q A

theorem total_nonneg : 0 ≤ total L μ q :=
  Finset.sum_nonneg fun _ _ => part_nonneg _ _ _ _

theorem total_le : total L μ q ≤ Fintype.card (Face X) * (1-value L μ q) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun A _ => part_le L μ q A)
  simpa [total, mul_sub] using h

end OrderedPhases.Power.Faces
