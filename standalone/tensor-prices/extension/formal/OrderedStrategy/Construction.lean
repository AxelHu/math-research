module

public import OrderedStrategy.Extension

@[expose] public section

/-!
# Strategy and integral separation for every square-divisible alphabet
-/

namespace OrderedPhases.Strategy

open OrderedPhases.Defect

variable {p : ℕ} [Fact p.Prime] {I X D : Type} [Fintype I] [Fintype X]
    [Fintype D] [DecidableEq D]

/-- The monomial strategy has an integral witness against locality.
Consequently even an injective change of answer group cannot make the
target local, for the same signed evaluation stays nonzero. -/
def Separates (L : I × ZMod p → X → D) (q : X → ZMod p) : Prop :=
  Realizes L q ∧ ∃ n ∈ relations L, eval q n = 1

theorem Separates.nonlocal_after_embedding {L : I × ZMod p → X → D}
    {q : X → ZMod p} (h : Separates L q) {A : Type*} [AddCommGroup A]
    (χ : ZMod p →+ A) (hχ : Function.Injective χ) : ¬Local L (χ ∘ q) := by
  obtain ⟨_,n,hn,he⟩ := h
  intro hl
  have ha := local_vanishes hl hn
  have hb : χ (eval q n) = eval (χ ∘ q) n := by
    simp only [eval_apply, map_sum, map_zsmul, Function.comp_apply]
  rw [he, ha] at hb
  exact one_ne_zero (hχ (hb.trans (map_zero χ).symm))

theorem Separates.nonlocal {L : I × ZMod p → X → D}
    {q : X → ZMod p} (h : Separates L q) : ¬Local L q :=
  h.nonlocal_after_embedding (AddMonoidHom.id _) Function.injective_id

omit [Fintype D] in
theorem readout_separates [DecidableEq I] (hi : 3 ≤ Fintype.card I)
    {Y : Type} [CommGroup Y] [Fintype Y] [DecidableEq Y] (v : Digits p Y)
    (ι : Y → D) (hι : Function.Injective ι) :
    Separates (fun (j : I × ZMod p) x => ι (readout v j x)) (target v) := by
  obtain ⟨e⟩ : Nonempty (Fin 3 ↪ I) := Function.Embedding.nonempty_of_card_le
    (by simpa only [Fintype.card_fin] using hi)
  let : Nonempty I := ⟨e 0⟩
  exact ⟨readout_realizes v ι hι, paddedWitness v e,
    padded_balanced v e ι, eval_paddedWitness v e⟩

/-- The abelian case works on the full cube, with all columns surjective. -/
theorem exists_surjective_strategy [DecidableEq I] (hi : 3 ≤ Fintype.card I)
    [CommGroup D] (h : p^2 ∣ Nat.card D) :
    ∃ (L : I × ZMod p → (I → D) →* D) (q : (I → D) → ZMod p),
      (∀ j, Function.Surjective (L j)) ∧ Separates (fun j x => L j x) q := by
  obtain ⟨v⟩ := Digits.of_square_dvd_card h
  exact ⟨readout v, target v, readout_surjective v, readout_separates hi v id Function.injective_id⟩

/-- In the noncommutative case use the cube of an abelian subgroup. -/
theorem exists_strategy (hi : 3 ≤ Fintype.card I) [Group D] (h : p^2 ∣ Nat.card D) :
    ∃ (X : Type) (_ : Group X) (_ : Fintype X)
      (L : I × ZMod p → X →* D) (q : X → ZMod p), Separates (fun j x => L j x) q := by
  classical
  obtain ⟨Y,hY⟩ := Sylow.exists_subgroup_card_pow_prime p h
  let : CommGroup Y := IsPGroup.commGroupOfCardEqPrimeSq hY
  let : Fintype Y := Fintype.ofFinite Y
  obtain ⟨v⟩ := Digits.of_card hY
  exact ⟨I → Y, inferInstance, inferInstance, fun j => Y.subtype.comp (readout v j), target v,
    readout_separates hi v Y.subtype Subtype.val_injective⟩

end OrderedPhases.Strategy
