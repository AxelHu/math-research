import Price
import OneBudget
import ToleranceClocks.Colour
import Mathlib.Tactic.Zify

/-!
# A common exact bound for one authorized deletion

For zero costs first remove all free labels. In the one-unit budget the
remaining quantitative parameter is the number of labels of cost one.
-/

noncomputable section
namespace ToleranceBundle
open Finset ToleranceTrees ToleranceClocks TolerancePairs
open scoped Classical

def peak (d m : ℕ) := min m ((d+3) / 2)

def profile (d m : ℕ) :=
  if m ≤ 1 then d else peak d m * (d+3 - peak d m) - 1

variable {d m : ℕ}

lemma peak_facts (d : ℕ) (hm : 2 ≤ m) :
    1 ≤ peak d m ∧ peak d m ≤ m ∧ peak d m ≤ d+1 ∧
      (d = 0 ∨ 2 ≤ peak d m) ∧ 2*peak d m ≤ d+3 ∧
      (peak d m = m ∨ d+3 ≤ 2*peak d m+1) := by
  unfold peak
  omega

lemma profile_size (d : ℕ) (hm : 2 ≤ m) :
    profile d m + 1 = peak d m * (d+3 - peak d m) := by
  obtain ⟨ha,_,hb,_⟩ := peak_facts d hm
  have hp := Nat.mul_pos ha (show 0 < d+3-peak d m by omega)
  unfold profile
  rw [if_neg (by omega)]
  omega

theorem profile_max (d : ℕ) (hm : 2 ≤ m) (t : ℕ) (ht : t ≤ m) :
    t*(d+3) ≤ profile d m + 1 + t*t := by
  rw [profile_size d hm]
  obtain ⟨_,_,hb,_,hc,hd⟩ := peak_facts d hm
  have hx : d+3-peak d m + peak d m = d+3 := by omega
  rcases le_or_gt t (peak d m) with h|h
  · have hy : t+peak d m ≤ d+3 := by omega
    zify at h hx hy ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy)]
  have hy : d+3 ≤ t+peak d m := by omega
  zify at h hx hy ⊢
  nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hy)]

lemma profile_le (d m : ℕ) : d ≤ profile d m := by
  by_cases h : 2 ≤ m
  · have ht := profile_max d h 1 (by omega)
    simp only [one_mul] at ht
    omega
  simp [profile,show m ≤ 1 by omega]

variable {V : Type} [DecidableEq V] [Fintype V] {K : Family V} {D : Finset V}

theorem ignore_clock (hk : Presented K d) (Z : Finset V) :
    Presented (ignoreSet Z K) d := by
  obtain ⟨c,hc⟩ := hk
  apply build (ignore_closed hc.closed Z) (fun S => c.score (S \ Z))
    (fun _ _ h => c.mono (sdiff_subset_sdiff h Subset.rfl))
  · intro S hs T e
    exact mem_ignore.mpr (hc.stable _ (mem_ignore.mp hs) _ e)
  intro S
  let i := c.score (S \ Z)
  refine ⟨c.lo i,c.hi i ∪ Z,?_,fun hs => hc.cheap _ (mem_ignore.mp hs),hc.cost _⟩
  intro T
  rw [c.read]
  have hf := (c.locate (show c.score (S \ Z) = i from rfl)).1
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨h1.trans sdiff_subset,?_⟩
    intro u hu
    by_cases he : u ∈ Z
    · exact mem_union_right _ he
    exact mem_union_left _ (h2 (mem_sdiff.mpr ⟨hu,he⟩))
  rintro ⟨h1,h2⟩
  exact ⟨fun _ e => mem_sdiff.mpr ⟨h1 e,(mem_sdiff.mp (hf e)).2⟩,
    fun _ e => (mem_union.mp (h2 (mem_sdiff.mp e).1)).resolve_right (mem_sdiff.mp e).2⟩

lemma small (hk : Closed K) (hd : #D ≤ 1) : allow D K = ignoreSet D K := by
  ext S
  rw [Permission.allow_iff,mem_ignore]
  exact ⟨fun ⟨_,ha,_,hs⟩ => hk (sdiff_subset_sdiff Subset.rfl ha) hs,
    fun hs => ⟨D,Subset.rfl,hd,hs⟩⟩

theorem profile_clock (hk : Presented K d) (D : Finset V) :
    Presented (allow D K) (profile d #D) := by
  by_cases h : #D ≤ 1
  · obtain ⟨c,hc⟩ := hk
    rw [small hc.closed h,profile,if_pos h]
    exact ignore_clock ⟨c,hc⟩ D
  exact Permission.restricted hk (by omega) fun t _ ht => profile_max d (by omega) t ht

theorem profile_leray {k : Type*} [Field k] (hk : Closed K)
    (hr : LerayColours.Leray k (faces K) d) (D : Finset V) :
    LerayColours.Leray k (faces (allow D K)) (profile d #D) := by
  by_cases h : #D ≤ 1
  · rw [small hk h,profile,if_pos h]
    exact ignore_leray hk hr D
  rw [same_allowed,LerayColours.ordinary_iff]
  exact LerayColours.restricted (lower hk) (LerayColours.ordinary_iff.mp hr) (profile_le _ _)
    fun t _ ht => profile_max d (by omega) t ht

theorem weighted_profile (hk : Presented K d) (w : V → ℕ) :
    Presented (weighted w 1 K) (profile d #(unitLabels w)) := by
  obtain ⟨c,hc⟩ := hk
  rw [budget_one hc.closed]
  exact profile_clock (ignore_clock ⟨c,hc⟩ _) _

theorem weighted_profile_leray {k : Type*} [Field k] (hk : Closed K)
    (hr : LerayColours.Leray k (faces K) d) (w : V → ℕ) :
    LerayColours.Leray k (faces (weighted w 1 K)) (profile d #(unitLabels w)) := by
  rw [budget_one hk]
  exact profile_leray (ignore_closed hk _) (ignore_leray hk hr _) _

theorem restricted_colour {I : Type} [DecidableEq I] (hk : Presented K d) (D : Finset V)
    (χ : V → I) (h : ∀ S, rainbow χ S → #S ≤ profile d #D+1 → S ∈ allow D K) :
    ∃ C : Finset I, #C ≤ profile d #D ∧ {x ∈ (univ : Finset V) | χ x ∉ C} ∈ allow D K :=
  colour (profile_clock hk D) χ h

end ToleranceBundle
