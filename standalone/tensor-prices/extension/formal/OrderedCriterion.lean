module

public import OrderedDefect.Obstruction
public import OrderedPowers.Construction
public import OrderedSquarefree
public import Mathlib.Data.Nat.Squarefree

@[expose] public section

/-!
# The universal squarefree criterion for group readouts

A fixed target is tested on all finite group domains and all nonempty
finite families. A single family need not detect a square divisor.
For an abelian target it suffices to test surjections on its own cube.
-/

namespace OrderedPhases

namespace Defect

theorem digit_test (p : ℕ) [Fact p.Prime] : DigitObstruction p :=
  @obstruction p _

theorem witness_order {p : ℕ} [Fact p.Prime] {Y D : Type} [CommGroup Y] [Fintype Y]
    [DecidableEq Y] (v : Digits p Y) (e : Y → D) (he : Function.Injective e)
    (k : ℤ) (w : Word (Fin 3 → Y)) (hc : Cancels (fun j x => e (v.readout j x)) w)
    (hw : count w = k • v.witness) : (p : ℤ) ∣ k :=
  v.prime_dvd_of_witness_multiple (digit_test p) e he k w hc hw

end Defect

namespace Squarefree

theorem universal {K : Type} [Group K] [Finite K] [DecidableEq K] :
    _root_.Squarefree (Nat.card K) ↔
      ∀ {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I] [Nonempty I]
        (L : I → G →* K), Lifts (fun i => L i) := by
  constructor
  · intro h G I _ _ _ _ _ L
    exact lifts_of_order L h
  · intro h
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨G,_,_,_,L,hn⟩ :=
      Defect.exists_nonlifting_readouts (K := K) (Defect.digit_test p) (by rwa [sq])
    exact hn (h L)

theorem cube {K : Type} [CommGroup K] [Fintype K] [DecidableEq K] :
    _root_.Squarefree (Nat.card K) ↔
      ∀ {I : Type} [Fintype I] [Nonempty I] (L : I → (Fin 3 → K) →* K),
        (∀ i, Function.Surjective (L i)) → Lifts (fun i => L i) := by
  constructor
  · intro h I _ _ L _
    exact lifts_of_order L h
  · intro h
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨L,hs,hn⟩ :=
      Defect.exists_surjective_nonlifting_readouts (K := K) (Defect.digit_test p) (by rwa [sq])
    exact hn (h L hs)

end Squarefree
end OrderedPhases
