module

public import DigitPower

/-!
# The squarefree criterion with the actual joint scalar optimum
-/

@[expose] public section

namespace OrderedPhases.Squarefree

open Power Defect

theorem uniform_criterion {K : Type} [Group K] [Finite K] :
    _root_.Squarefree (Nat.card K) ↔
      ∀ {G I : Type} [Group G] [Fintype G] [Fintype I] [Nonempty I] (L : I → G →* K)
        (τ : ℝ), 0 < τ → Power.Uniform (fun i => L i) τ := by
  classical
  constructor
  · intro h G I _ _ _ _ L τ hτ
    exact uniform L (fun i => h.squarefree_of_dvd (L i).range.card_subgroup_dvd_card) hτ
  · intro h
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨Y,hY⟩ := Sylow.exists_subgroup_card_pow_prime (G := K) p
      (show p^2 ∣ Nat.card K by rwa [sq])
    let : CommGroup Y := IsPGroup.commGroupOfCardEqPrimeSq hY
    let : Fintype Y := Fintype.ofFinite Y
    obtain ⟨v⟩ := Digits.of_card hY
    exact v.fails Y.subtype Subtype.val_injective
      (h (fun j => Y.subtype.comp (v.readout j)) _ (by positivity))

theorem cube_criterion {K : Type} [CommGroup K] [Fintype K] :
    _root_.Squarefree (Nat.card K) ↔
      ∀ {I : Type} [Fintype I] [Nonempty I] (L : I → (Fin 3 → K) →* K),
        (∀ i, Function.Surjective (L i)) →
        Power.Uniform (fun i => L i) (1 / Fintype.card (Fin 3 → K)) := by
  classical
  constructor
  · intro h I _ _ L _
    exact uniform_criterion.mp h L _ (by positivity)
  · intro h
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨v⟩ := Digits.of_square_dvd_card (show p^2 ∣ Nat.card K by rwa [sq])
    exact v.fails id Function.injective_id (h v.readout v.readout_surjective)

end OrderedPhases.Squarefree
