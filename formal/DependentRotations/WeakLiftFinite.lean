import DependentRotations.WeakLiftTree
import Mathlib.Order.Preorder.Finite

/-!
# Exact lifting for every finite sample of a rooted tree
-/

noncomputable section
namespace DependentRotations.Mixing.Two
open Single
open scoped commutatorElement

variable {I K : Type*} [PartialOrder I] [OrderBot I] [Group K]
  {H : Subgroup K} {d : K → K → ℝ} {a b : H} {s C η : ℝ} {x : I → H} {τ : I → ℝ}

theorem finite_lift (hd : BracketDistance d) (hC : 0 ≤ C / s) (ho : LiftsAt d a b s C η)
    (hx : SmallTree d s C η x τ) (S : Finset I) (hbot : ⊥ ∈ S) :
    ∃ F : I → H × H, MeshFit d a b s C x τ F S := by
  classical
  induction S using Finset.eraseInduction with
  | _ S ih =>
    obtain ⟨t, ht, hmax⟩ := S.exists_maximal ⟨⊥, hbot⟩
    by_cases hz : t = ⊥
    · subst t
      have uniqueVertex (i) (hi : i ∈ S) : i = ⊥ := le_antisymm (hmax hi bot_le) bot_le
      refine ⟨fun _ => 1, rfl, ?_, ?_⟩
      · intro i hi
        simp [uniqueVertex i hi, hx.start, imagePair, moves, commutatorElement_def]
      · intro i hi j hj _
        simp [uniqueVertex i hi, uniqueVertex j hj, free_diag hd]
    have hbot' : ⊥ ∈ S.erase t := Finset.mem_erase.mpr ⟨Ne.symm hz, hbot⟩
    obtain ⟨F, hF⟩ := ih t ht hbot'
    let R := (S.erase t).filter (· ≤ t)
    have has : ⊥ ∈ R := Finset.mem_filter.mpr ⟨hbot', bot_le⟩
    obtain ⟨r, hr, hlast⟩ := R.exists_maximal ⟨⊥, has⟩
    obtain ⟨hr', hrt⟩ := Finset.mem_filter.mp hr
    have hparent (i) (hi : i ∈ S.erase t) (hit : i ≤ t) : i ≤ r := by
      rcases hx.branch i r t hit hrt with h | h
      · exact h
      · exact hlast (Finset.mem_filter.mpr ⟨hi, hit⟩) h
    obtain ⟨q, hq, hinc⟩ := append_lift hd hC ho hx hF hbot' hr' hrt hparent
    let G (i : I) := if i = t then q else F i
    have hG (i) (hi : i ≠ t) : G i = F i := if_neg hi
    have hGt : G t = q := if_pos rfl
    refine ⟨G, (hG ⊥ (Ne.symm hz)).trans hF.root, ?_, ?_⟩
    · intro i hi
      by_cases hit : i = t
      · rw [hit, hGt, hq]
      · rw [hG i hit, hF.image i (Finset.mem_erase.mpr ⟨hit, hi⟩)]
    · intro i hi j hj hij
      by_cases hit : i = t
      · subst i
        have he : j = t := le_antisymm (hmax hj hij) hij
        rw [he, free_diag hd, sub_self, mul_zero]
      have hi' := Finset.mem_erase.mpr ⟨hit, hi⟩
      rw [hG i hit]
      by_cases hjt : j = t
      · subst j
        rw [hGt]
        exact hinc i hi' hij
      rw [hG j hjt]
      exact hF.step i hi' j (Finset.mem_erase.mpr ⟨hjt, hj⟩) hij

end DependentRotations.Mixing.Two
