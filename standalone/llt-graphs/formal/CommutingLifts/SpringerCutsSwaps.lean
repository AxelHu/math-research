module
public import CommutingLifts.SpringerCutsPrefix

/-!
# Weyl permutations of unit cost are matchings at equal parts
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace SpringerCuts

open Finset
open scoped Classical

namespace Prefix

variable {u : ℕ → ℤ} {w : ℕ → ℕ} {k a b : ℕ}

theorem exchange (hu : StrictAnti u) (inj : Function.Injective w)
    (hc : cost u w k ≤ 1)
    (ha : a ∈ missing w k) (hb : b ∈ extra w k) :
    a+1 = k ∧ b = k ∧ u a = u b + 1 := by
  have h := (cross hu inj ha hb).trans hc
  have l := mem_range.mp (mem_sdiff.mp ha).1
  have g := mt mem_range.mpr (mem_sdiff.mp hb).2
  have d := hu (show a < b by omega)
  by_cases ab : a+1 < b
  · have := hu ab
    have := hu (show a < a+1 by omega)
    omega
  omega

theorem point (hu : StrictAnti u) (inj : Function.Injective w)
    (hc : cost u w k ≤ 1) (h : moved w k) :
    k-1 ∈ missing w k ∧ k ∈ extra w k ∧
    u (k-1) = u k + 1 ∧ cost u w k = 1 := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := changes inj h
  obtain ⟨l, g, e⟩ := exchange hu inj hc ha hb
  have pos := positive hu inj h
  exact ⟨show k-1 ∈ missing w k from (show a = k-1 by omega) ▸ ha,
    g ▸ hb, by rw [show k-1 = a by omega, ← g]; exact e, by omega⟩

theorem disjoint (hu : StrictAnti u) (inj : Function.Injective w)
    (hc : ∀ i, cost u w i ≤ 1) (h : moved w k) :
    ¬ moved w (k+1) := by
  intro f
  have l := (mem_sdiff.mp (point hu inj (hc k) h).2.1).1
  have m := (point hu inj (hc (k+1)) f).1
  rw [Nat.add_sub_cancel] at m
  exact (mem_sdiff.mp m).2 ((image_mono w (range_mono (Nat.le_succ k))) l)

lemma fixed (h : ¬moved w k) : (range k).image w = range k := not_ne_iff.mp h

theorem swap (hu : StrictAnti u) (inj : Function.Injective w)
    (hc : ∀ i, cost u w i ≤ 1) (h : moved w (k+1)) :
    w k = k+1 ∧ w (k+1) = k := by
  have p := point hu inj (hc _) h
  have small := fixed (fun f => disjoint hu inj hc f h)
  have big := fixed (disjoint hu inj hc h)
  have a := (mem_sdiff.mp p.1).2
  rw [Nat.add_sub_cancel] at a
  have b := (mem_sdiff.mp p.2.1).1
  rw [range_add_one, image_insert, small, mem_insert, mem_range] at b
  have c : k ∈ (range (k+1+1)).image w := by rw [big, mem_range]; omega
  rw [range_add_one, image_insert, mem_insert] at c
  exact ⟨(b.resolve_right (by omega)).symm, (c.resolve_right a).symm⟩

theorem untouched (h : ¬ moved w k) (f : ¬ moved w (k+1)) : w k = k := by
  have l : k ∈ (range (k+1)).image w := by rw [fixed f, mem_range]; omega
  rw [range_add_one, image_insert, fixed h, mem_insert, mem_range] at l
  exact (l.resolve_right (by omega)).symm

theorem tied {v : ℕ → ℤ} (hv : Antitone v) (inj : Function.Injective w)
    (hc : cost (fun i => v i - i) w (k+1) ≤ 1) (h : moved w (k+1)) :
    v k = v (k+1) := by
  have hu : StrictAnti (fun i => v i - i) := by
    intro i j hij
    have := hv hij.le
    dsimp
    omega
  have e := (point hu inj hc h).2.2.1
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at e
  omega

end Prefix

end SpringerCuts

end
end CommutingLifts
