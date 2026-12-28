module
public import CommutingLifts.CumulantsSubposet

/-!
# The upper interval of partitions identifying two colors
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Restrictions
open Chains
open scoped Classical
variable {s : ℕ} {i j : Clr (s+1)}

/-- A choice of coordinates for fusing two distinct colors. The marked
zero color is preserved even if one of the endpoints is the zero color. -/
structure Fusion (i j : Clr (s+1)) where
  q : Clr (s+1) → Clr s
  pick : Clr s → Clr (s+1)
  q_zero : q none = none
  pick_zero : pick none = none
  section_q : ∀ u, q (pick u) = u
  eq : q i = q j
  ne : i ≠ j
  moves : ∀ u, pick (q u) = u ∨ u = i ∧ pick (q u) = j ∨ u = j ∧ pick (q u) = i

namespace Fusion

def reverse (H : Fusion i j) : Fusion j i where
  q := H.q
  pick := H.pick
  q_zero := H.q_zero
  pick_zero := H.pick_zero
  section_q := H.section_q
  eq := H.eq.symm
  ne := H.ne.symm
  moves u := (H.moves u).imp_right Or.symm

theorem choose_first (a : Fin (s+1)) (h : some a ≠ j) :
    Nonempty (Fusion (some a) j) := by
  let f := Option.map a.succAbove
  have inj : Function.Injective f := by
    intro u v he
    cases u <;> cases v <;> simp [f] at he ⊢
    exact he
  let p := Function.invFun f
  have hp : Function.LeftInverse p f := Function.leftInverse_invFun inj
  have fix (u : Clr (s+1)) (hu : u ≠ some a) : f (p u) = u := by
    cases u with
    | none => exact congrArg f (hp none)
    | some u =>
      obtain ⟨v,rfl⟩ := Fin.exists_succAbove_eq (fun e => hu (congrArg some e))
      exact congrArg f (hp (some v))
  let q := fun u => if u = some a then p j else p u
  refine ⟨q,f,?_,rfl,?_,?_,h,?_⟩
  · exact hp none
  · intro u
    have hu : f u ≠ some a := by
      cases u with
      | none => exact nofun
      | some v => exact fun he => a.succAbove_ne v (Option.some.inj he)
    simpa only [q,ite_eq_right hu] using hp u
  · simp [q]
  · intro u
    by_cases hu : u = some a
    · exact .inr (.inl ⟨hu,by rw [show q u = p j by simp [q,hu],fix j h.symm]⟩)
    · exact .inl (by simpa [q,hu] using fix u hu)

theorem available (h : i ≠ j) : Nonempty (Fusion i j) := by
  cases i with
  | some a => exact choose_first a h
  | none =>
    cases j with
    | none => exact (h rfl).elim
    | some b => exact (choose_first b h.symm).map reverse

variable (H : Fusion i j)

def region : Subposet (s+1) s where
  inc := Setoid.comap H.q
  top := Setoid.comap_top _
  order a b := by
    constructor
    · intro h x y he
      have hh : a (H.q (H.pick x)) (H.q (H.pick y)) := by rw [H.section_q,H.section_q]; exact he
      have hx : b (H.q (H.pick x)) (H.q (H.pick y)) :=
        h (x := H.pick x) (y := H.pick y) hh
      rwa [H.section_q,H.section_q] at hx
    · exact fun h _ _ he => h he

theorem joined (π : Part s) : H.region.inc π i j := by
  change π (H.q i) (H.q j)
  rw [H.eq]

theorem covers (π : Part (s+1)) (h : π i j) : ∃ η, H.region.inc η = π := by
  have he (x) : π x (H.pick (H.q x)) := by
    rcases H.moves x with hx|⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [hx]
    · rw [h₂,h₁]; exact h
    · rw [h₂,h₁]; exact π.symm h
  refine ⟨Setoid.comap H.pick π,Setoid.ext fun a b => ?_⟩
  exact ⟨fun hab => π.trans (π.trans (he a) hab) (π.symm (he b)),
    fun hab => π.trans (π.trans (π.symm (he a)) hab) (he b)⟩

theorem cells {n : ℕ} (l : Cell (Part (s+1)) n) :
    (∃ k, H.region.cell k = l) ↔ (l.val.headD ⊤) i j := by
  constructor
  · rintro ⟨k,rfl⟩
    rw [Subposet.cell, H.region.head]
    exact H.joined _
  · intro h
    exact H.region.lift_cell fun x hx => H.covers x (l.property.start_le x hx h)

end Fusion
end Restrictions

end Cumulants

end
end CommutingLifts
