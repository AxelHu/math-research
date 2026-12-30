module

public import PhaseDetection.LocalExtension

@[expose] public section

/-!
# Local additive phases

The coefficient group is written additively. Divisibility is used for
extending a character off the code, even for a nonsaturated lattice.
-/

namespace PhaseRigidity

variable {A X Y Z J : Type*} [AddCommGroup A] [Fintype J]

/-- One arbitrary single-column function per labeled readout. -/
def Factors (L : J → X → Y) (f : X → A) : Prop :=
  ∃ h : J → Y → A, ∀ x, f x = ∑ j, h j (L j x)

/-- A pair of inputs is read through the same column. -/
def pairs (L : J → X → Y) (j : J) (t : X × X) := (L j t.1, L j t.2)

namespace Factors

variable {L : J → X → Y} {f g : X → A}

theorem zero : Factors L (fun _ => (0 : A)) := ⟨fun _ _ => 0, by simp⟩

theorem add (hf : Factors L f) (hg : Factors L g) : Factors L (fun x => f x + g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨fun j t => a j t + b j t, fun x => by simp only [ha,hb,Finset.sum_add_distrib]⟩

theorem sub (hf : Factors L f) (hg : Factors L g) : Factors L (fun x => f x - g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨fun j t => a j t - b j t, fun x => by simp only [ha,hb,Finset.sum_sub_distrib]⟩

theorem sum {S : Type*} (s : Finset S) (a : S → X → A) (h : ∀ i ∈ s, Factors L (a i)) :
    Factors L (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (A := A) (L := L))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun t ht => h t (by simp [ht]))

theorem congr (hf : Factors L f) (h : ∀ x, f x = g x) : Factors L g := funext h ▸ hf

end Factors

variable [AddCommGroup X] [AddCommGroup Y]

/-- Unnormalized polarization. -/
def polar (f : X → A) (x y : X) := f (x+y) - f x - f y

theorem polar_symm (f : X → A) (x y : X) : polar f x y = polar f y x := by
  unfold polar
  rw [add_comm x y,sub_right_comm]

theorem polar_sub (f g : X → A) (x y : X) :
    polar (fun t => f t - g t) x y = polar f x y - polar g x y := by
  unfold polar
  simp only [sub_eq_add_neg,neg_add_rev,neg_neg]
  abel

theorem polar_zero_origin {f : X → A} (h : polar f 0 0 = 0) : f 0 = 0 := by
  simpa [polar] using h

theorem Factors.polarize {L : J → X → Y} {f : X → A} (hf : Factors L f)
    (ha : ∀ j x y, L j (x+y) = L j x + L j y) :
    Factors (pairs L) (fun t => polar f t.1 t.2) := by
  obtain ⟨h,hh⟩ := hf
  refine ⟨fun j t => polar (h j) t.1 t.2, fun t => ?_⟩
  simp only [polar,hh,pairs,ha,Finset.sum_sub_distrib]

theorem Factors.of_additive [IsDivisibleBy A ℕ] {L : J → X → Y} {f : X → A}
    (ha : ∀ j x y, L j (x+y) = L j x + L j y)
    (hs : Function.Injective (fun x j => L j x))
    (hf : ∀ x y, polar f x y = 0) : Factors L f := by
  classical
  let r : X →+ (J → Y) := AddMonoidHom.mk' (fun x j => L j x)
    (fun x y => funext fun j => ha j x y)
  let g : X →+ A := AddMonoidHom.mk' f (fun x y => by
    have h := hf x y
    unfold polar at h
    rw [sub_eq_zero, sub_eq_iff_eq_add, add_comm (f y)] at h
    exact h)
  obtain ⟨u,hu⟩ := PhaseDetection.Local.extend r.toIntLinearMap g.toIntLinearMap
    (by rw [LinearMap.ker_eq_bot.mpr (show Function.Injective r.toIntLinearMap from hs)]
        exact bot_le)
  refine ⟨fun j y => u (Pi.single j y), fun x => ?_⟩
  change g.toIntLinearMap x = ∑ j, u (Pi.single j (r x j))
  rw [← map_sum,Finset.univ_sum_single]
  exact (hu x).symm

end PhaseRigidity
