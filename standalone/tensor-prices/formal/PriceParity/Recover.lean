module
public import PriceParity.Exclude

@[expose] public section

/-!
# The unshifted quadratic pencils must agree

Use the first quadratic remainder as a probe for both remainders.
Its identity pair has no defects, so the second remainder admits a
transfer with injective forward and surjective backward map. Reverse
the roles to compare dimensions. This avoids any structural theorem
on quiver representations or on cancellation of their summands.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

variable {a b : Code K I}

lemma Probe.full (p : Probe L a b) (h : ∀ d, ¬ p.has d) :
    Function.Injective p.into ∧ Function.Surjective p.back := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    exact show x = 0 from by_contra fun hn => h (.inl ⟨x,hn⟩) hx
  apply LinearMap.range_eq_top.mp
  by_contra hn
  exact h (.inr ⟨LinearMap.range p.back,hn⟩) (fun x => ⟨x,rfl⟩)

def Probe.diagonal (ha : Quadratic L a.phase) : Probe L a a :=
  ⟨1,1,ha,⟨fun _ _ => rfl⟩⟩

lemma Probe.clean (ha : Quadratic L a.phase) : ∀ d, ¬ (Probe.diagonal ha).has d := by
  rintro (v|U) h
  · exact v.property h
  exact U.property (top_unique fun x _ => h x)

theorem recover_probe (ha : Quadratic L a.phase)
    (h : ∀ s, probes L a a s = probes L a b s) :
    ∃ p : Probe L a b, Function.Injective p.into ∧ Function.Surjective p.back := by
  have he := no_defects (Probe.has (L := L) (q := a) (a := a))
    (Probe.has (L := L) (q := a) (a := b)) h
  have : Nonempty {p : Probe L a a // ∀ d, ¬ p.has d} :=
    ⟨Probe.diagonal ha,Probe.clean ha⟩
  have hp := Nat.card_pos (α := {p : Probe L a a // ∀ d, ¬ p.has d})
  rw [he] at hp
  obtain ⟨⟨p,hp'⟩⟩ := (Nat.card_pos_iff.mp hp).1
  exact ⟨p,p.full hp'⟩

theorem quadratic_recovery (ha : Quadratic L a.phase) (hb : Quadratic L b.phase)
    (h : ∀ q s, probes L q a s = probes L q b s) : SamePairing L a b := by
  obtain ⟨p,hp,hs⟩ := recover_probe ha (h a)
  obtain ⟨r,hr,_⟩ := recover_probe hb (fun s => (h b s).symm)
  have hc := le_antisymm (Nat.card_le_card_of_injective p.into hp)
    (Nat.card_le_card_of_injective r.into hr)
  exact ⟨LinearEquiv.ofBijective p.into ((Nat.bijective_iff_injective_and_card _).mpr ⟨hp,hc⟩),
    LinearEquiv.ofBijective p.back ((Nat.bijective_iff_surjective_and_card _).mpr ⟨hs,hc.symm⟩),
    p.tr⟩

theorem remainder_law (L : J → I → K) : RemainderLaw L :=
  fun _ hm _ _ p r hp hr h =>
    quadratic_recovery p.hq r.hq (fun q s => remainder_counts q s hp hr hm h)

theorem matching_law (L : J → I → K) : Matching L := matching (remainder_law L)


end
end PhasePrices.Parity
