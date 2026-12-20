import SharpChain.Witness
import Mathlib.Data.ZMod.Basic

/-! An explicit order-four plane from the cyclic difference set in
Z/21Z. The only finite check concerns four entries of a five-point set. -/

namespace SharpChain.Profile.Plane

def differences : Finset (ZMod 21) := {0,1,4,14,16}

theorem distinct_differences :
    ∀ a ∈ differences, ∀ b ∈ differences, ∀ c ∈ differences, ∀ d ∈ differences,
      a-b = c-d → a=b ∨ a=c := by decide

def incidence (x y : ZMod 21) : Prop := y-x ∈ differences

theorem plane_four_free : FourFree incidence := by
  intro x z y t hxy hxt hzy hzt
  have he : (y-x)-(t-x) = (y-z)-(t-z) := by ring
  rcases distinct_differences _ hxy _ hxt _ hzy _ hzt he with h|h
  · exact Or.inr (by simpa only [sub_add_cancel] using congrArg (fun v => v+x) h)
  exact Or.inl (by simpa only [sub_sub_cancel] using congrArg (fun v => y-v) h)

noncomputable section
open scoped Classical

theorem row_count (x : ZMod 21) : ∑ y, cell (incidence x y) = 5 := by
  let e : ZMod 21 ≃ ZMod 21 :=
    ⟨fun y => y-x, fun y => y+x, fun y => sub_add_cancel y x, fun y => add_sub_cancel_right y x⟩
  have hc : differences.card = 5 := by decide
  calc
    _ = ∑ y, cell (y ∈ differences) := Equiv.sum_comp e (fun y => cell (y ∈ differences))
    _ = ∑ y ∈ differences, cell (y ∈ differences) :=
      (Finset.sum_subset (Finset.subset_univ differences)
        (f := fun y => cell (y ∈ differences)) (fun y _ hy => if_neg hy)).symm
    _ = ∑ _ ∈ differences, (1:ℝ) := Finset.sum_congr rfl fun _ hy => if_pos hy
    _ = 5 := by simp [hc]

theorem plane_missing : missingCount incidence = 336 := by
  have he : (edgeCount incidence:ℝ) = 105 := by
    rw [count_cast]
    simp only [row_count,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
    norm_num
  have he' : edgeCount incidence = 105 := by exact_mod_cast he
  have h := count_complement incidence
  rw [ZMod.card,he'] at h
  omega

def witness (W : ℕ → ℕ) (h1 : 21 ≤ W 1) (h2 : 21 ≤ W 2) :
    Witness W 3 42 (200/189) := by
  refine Incidence.witness plane_four_free (by decide) (fun _ => by decide)
    (by norm_num : (0:ℝ) < 5/189) (by norm_num [ZMod.card]) ?_ ?_ ?_
  · intro j hj hj'
    rw [ZMod.card,max_self]
    rcases show j = 1 ∨ j = 2 by omega with h|h
    · exact h.symm ▸ h1
    exact h.symm ▸ h2
  · norm_num [ZMod.card,plane_missing]
  norm_num

end
end SharpChain.Profile.Plane
