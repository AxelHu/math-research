module

public import OrderedPowers.Witness

@[expose] public section

/-!
# Homomorphic readouts for a target whose order is divisible by p squared

The existence of a balanced witness with the two digit identities and
mass p is unconditional. Only the final non-lifting corollaries have an
explicit argument for the separate ordered-word obstruction.
-/

namespace OrderedPhases.Defect

variable {p : ℕ}

/-- Exact input consumed from the ordered-word obstruction theorem. -/
def DigitObstruction (p : ℕ) : Prop :=
  ∀ {X D : Type} [Fintype X] [DecidableEq X]
    (f g : Fin 3 → X → ZMod p) (τ : X → ZMod p)
    (L : (Fin 3 × ZMod p) → X → D),
    (∀ x, τ x = ∑ i, f i x) →
    (∀ i a, ∃ u : D → ZMod p, ∀ x, u (L (i,a) x) = f i x) →
    (∀ i a, ∃ u : D → ZMod p, ∀ x, u (L (i,a) x) = g i x + a * τ x) →
    ∀ w : Word X, Cancels L w →
      (p : ℤ)^2 ∣ ∑ x, count w x * ((τ x).val : ℤ)

namespace Digits

variable {Y D : Type} [CommGroup Y] [DecidableEq Y] [Fintype Y]
    (v : Digits p Y)

/-- The obstruction only tests functions of an observed letter. An injection
of the alphabet therefore preserves the two required digit tests. -/
theorem square_dvd_mass_of_cancels (hobs : DigitObstruction p) (e : Y → D)
    (he : Function.Injective e) (w : Word (Fin 3 → Y))
    (hc : Cancels (fun j x => e (v.readout j x)) w) :
    (p : ℤ)^2 ∣ ∑ x, count w x * ((v.total x).val : ℤ) := by
  have hlow (i : Fin 3) (a : ZMod p) :
      ∃ u : D → ZMod p, ∀ x, u (e (v.readout (i,a) x)) = v.low (x i) := by
    refine ⟨fun y => v.low (Function.invFun e y), fun x => ?_⟩
    dsimp only
    rw [Function.leftInverse_invFun he]
    exact v.readout_low i a x
  have hhigh (i : Fin 3) (a : ZMod p) :
      ∃ u : D → ZMod p, ∀ x, u (e (v.readout (i,a) x)) = v.high (x i) + a * v.total x := by
    refine ⟨fun y => v.high (Function.invFun e y), fun x => ?_⟩
    dsimp only
    rw [Function.leftInverse_invFun he]
    exact v.readout_high i a x
  exact hobs (fun i x => v.low (x i)) (fun i x => v.high (x i)) v.total
    (fun j x => e (v.readout j x)) (fun _ => rfl) hlow hhigh w hc

variable [Fact p.Prime]

theorem prime_dvd_of_witness_multiple
    (hobs : DigitObstruction p) (e : Y → D) (he : Function.Injective e)
    (k : ℤ) (w : Word (Fin 3 → Y)) (hc : Cancels (fun j x => e (v.readout j x)) w)
    (hw : count w = k • v.witness) : (p : ℤ) ∣ k := by
  have hd := v.square_dvd_mass_of_cancels hobs e he w hc
  have hp : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [hw, v.witness_multiple_mass, sq] at hd
  exact (mul_dvd_mul_iff_right hp).mp hd

theorem readout_not_lifts [DecidableEq D] (hobs : DigitObstruction p) (e : Y → D)
    (he : Function.Injective e) : ¬Lifts (fun j x => e (v.readout j x)) := by
  intro h
  obtain ⟨w,hc,hw⟩ := h v.witness (v.witness_balanced e)
  have hd := v.square_dvd_mass_of_cancels hobs e he w hc
  rw [hw] at hd
  exact v.witness_mass_not_dvd hd

end Digits

/-- The domain can be taken to be the cube of a subgroup of order p squared.
The target itself need not be commutative. -/
theorem exists_nonlifting_readouts [Fact p.Prime] (hobs : DigitObstruction p)
    {K : Type} [Group K] [Finite K] [DecidableEq K] (h : p^2 ∣ Nat.card K) :
    ∃ (X : Type) (_ : Group X) (_ : Fintype X) (_ : DecidableEq X)
      (L : Fin 3 × ZMod p → X →* K), ¬Lifts (fun j x => L j x) := by
  classical
  obtain ⟨Y,hY⟩ := Sylow.exists_subgroup_card_pow_prime p h
  let : CommGroup Y := IsPGroup.commGroupOfCardEqPrimeSq hY
  let : Fintype Y := Fintype.ofFinite Y
  obtain ⟨v⟩ := Digits.of_card hY
  refine ⟨Fin 3 → Y, inferInstance, inferInstance, inferInstance,
    fun j => Y.subtype.comp (v.readout j), ?_⟩
  exact v.readout_not_lifts hobs Y.subtype Subtype.val_injective

/-- In a finite abelian target the three-coordinate example may be
taken on the full cube of the target with every column surjective. -/
theorem exists_surjective_nonlifting_readouts [Fact p.Prime] (hobs : DigitObstruction p)
    {K : Type} [CommGroup K] [Fintype K] [DecidableEq K] (h : p^2 ∣ Nat.card K) :
    ∃ L : Fin 3 × ZMod p → (Fin 3 → K) →* K,
      (∀ j, Function.Surjective (L j)) ∧ ¬Lifts (fun j x => L j x) := by
  obtain ⟨v⟩ := Digits.of_square_dvd_card h
  exact ⟨v.readout, v.readout_surjective, v.readout_not_lifts hobs id Function.injective_id⟩

end OrderedPhases.Defect
