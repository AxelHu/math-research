module

public import FourAlgebra.Dual
public import FourAlgebra.Obstruction
public import FourAlgebra.Perfect

@[expose] public section

/-!
# A pair of alternating forms with separated polarizations

Everything after the choice of a hard binary triple is deterministic.
The construction retains its matrix representative and both bijectivity
properties for use in the four-player application.
-/

namespace FourAlgebra

open Matrix

variable {n : ℕ}

def SecondStar (H : Mat n) (M U : Operator n) : Prop :=
  ∀ x y, pairing H (M (U x)) y + pairing H (M x) (U y) = pairing H (M x) y

/-- The upper-bound direction of the commutator formula on the four levels. -/
theorem image_bound {H : Mat n} (hh : Hᵀ = -H) (hs : H * H = -1)
    {T U M : Operator n} (hT : StarEquation H T) (hU : SecondStar H M U) :
    Nat.card (Set.range (T.comp M - M.comp T)) ≤ Nat.card (Set.range (U-T)) ^ 2 :=
  commutator_bound ZMod.stdAddChar ZMod.injective_stdAddChar
    (form H) (form_injective hh hs) T U M hT hU

/-- \`GoodPair H M k\` uses the first pairing J and K(x,y)=J(Mx,y).
The two bijectivities and injectivity imply nondegeneracy of J,K,J+K. -/
structure GoodPair (H : Mat n) (M : Operator n) (k : ℕ) : Prop where
  first : Function.Injective (form H)
  alternating (x : Space n) : pairing H x x = 0
  second (x : Space n) : pairing H (M x) x = 0
  selfAdjoint (x y : Space n) : pairing H (M x) y = pairing H x (M y)
  unit : Function.Bijective M
  sumUnit : Function.Bijective (AddMonoidHom.id (Space n) + M)
  commutator (T : Operator n) : StarEquation H T →
    2^(2*k) < Nat.card (Set.range (T.comp M - M.comp T))
  separated (T U : Operator n) : StarEquation H T → SecondStar H M U →
    2^k < Nat.card (Set.range (U-T))

/-- Deterministic reduction. The triple hypothesis unfolds to the conclusion
of the separate counting theorem. -/
theorem existence {k : ℕ} {H : Mat (1024*k)}
    (hh : Hᵀ = -H) (hs : H * H = -1)
    (hc : ∃ A B C : Bin (1024*k), HardTriple (binary H) A B C) :
    ∃ (P : Site → Site → Mat (1024*k)) (M : Operator (1024*k)),
      Represents (transport H P) M ∧ GoodPair H M k := by
  obtain ⟨P,M,hm,hcomm⟩ := size_1024 hc (adjoint H)
  have hinv := model_bijective hm
  refine ⟨P,M,hm,form_injective hh hs,pairing_alternating hh,
    transport_alternating hh hs (U := P) hm, transport_adjoint hh hs (U := P) hm,
    hinv.1,hinv.2,hcomm,?_⟩
  intro T U hT hU
  apply lt_of_not_ge
  intro h
  have hbound := (image_bound hh hs hT hU).trans (Nat.pow_le_pow_left h 2)
  rw [← pow_mul, mul_comm k] at hbound
  exact (hcomm T hT).not_ge hbound

end FourAlgebra
