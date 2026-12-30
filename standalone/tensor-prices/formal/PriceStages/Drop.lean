module

public import PriceFiber.Conclude
public import PriceDescent.Finiteness
public import PriceAttain.Staircase

/-! Necessity of every constraint at a strict drop. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Stages

open PhasePrices.Polar PhasePrices.Fiber PhasePrices.Spectrum PhasePrices.Attain Finset
open scoped Classical

variable {p a m n b r : ℕ} [hp : Fact p.Prime] [NeZero a]
variable {K : Type*} [Field K] [Fintype K] [CharP K p]
variable {V : Type*} [AddCommGroup V] [Module K V] [Fintype V]
variable {ι : Type*} [Fintype ι] [Nonempty ι] {L : ι → V →ₗ[K] K}
variable {f : (Fin m → V) → UnitAddCircle} {h : ℕ → ℕ}
local notation "U" => Fiber.readings L m


theorem not_room (ha : Fintype.card K = p^a) (hb : 0 < b)
    (hf : Profile U f h) (hdrop : h (b+1) < h b) :
    b ≤ h b ∧ h b ≡ b [MOD p-1] ∧ ¬ Room p b (Fin m) a b (h b) := by
  have hi : 0 < h b := by omega
  have hx := hf b hb
  obtain ⟨g,hg,hd⟩ := (hf (b+1) (by omega)).1
  have hfail : ¬ (b ≤ h b → h b ≡ b [MOD p-1] → Room p b (Fin m) a b (h b)) := by
    intro hl
    obtain ⟨v,hv,ht⟩ := drop_gap L f ha hb hi hl ⟨g,hg,hd.mono hdrop⟩ hx.1
    have h' := hx.2.2 (h b - 1) v hv (by rwa [Nat.sub_add_cancel hi])
    omega
  by_cases h₁ : b ≤ h b
  · by_cases h₂ : h b ≡ b [MOD p-1]
    · exact ⟨h₁,h₂,fun h => hfail (fun _ _ => h)⟩
    exact (hfail (fun _ h => (h₂ h).elim)).elim
  exact (hfail (fun h => (h₁ h).elim)).elim

theorem drop_bounds (ha : Fintype.card K = p^a) (hb : 0 < b)
    (hf : Profile U f h) (hdrop : h (b+1) < h b) :
    b ≤ h b ∧ h b ≡ b [MOD p-1] ∧
      (h b ≤ upper p a b ∨ (2 ≤ b ∧ 2 ≤ m ∧ h b ≤ b+p^a-1)) := by
  obtain ⟨hl,he,ht⟩ := not_room ha hb hf hdrop
  refine ⟨hl,he,?_⟩
  by_cases hu : h b ≤ upper p a b
  · exact Or.inl hu
  by_contra! hc
  refine ht ⟨lt_of_not_ge hu,fun hd c e hne => ?_⟩
  have hce : c.val ≠ e.val := fun h => hne (Fin.ext h)
  have := hc.2 hd (by omega)
  omega

end PhasePrices.Stages
