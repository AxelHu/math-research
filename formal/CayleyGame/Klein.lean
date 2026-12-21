import CayleyGame.Pairing
import Mathlib.GroupTheory.SpecificGroups.KleinFour

/-!
# Exact classification over the binary field

In the exceptional case, Burnside transfer maps onto the Klein group
with odd kernel. Pull back a nonsymmetric binary pairing whose diagonal
is one on all three nonzero vectors. The resulting alternating word
passes the test with any prescribed odd multiplicity.
-/

namespace CayleyGame

open Subgroup

abbrev Plane := Multiplicative (ZMod 2 × ZMod 2)

def planeForm (x y : Plane) : ZMod 2 :=
  x.toAdd.1 * y.toAdd.1 + x.toAdd.1 * y.toAdd.2 + x.toAdd.2 * y.toAdd.2

lemma plane_left (x y z : Plane) :
    planeForm (x*y) z = planeForm x z + planeForm y z := by
  unfold planeForm
  change (x.toAdd.1 + y.toAdd.1) * z.toAdd.1 + (x.toAdd.1 + y.toAdd.1) * z.toAdd.2 +
    (x.toAdd.2 + y.toAdd.2) * z.toAdd.2 = _
  ring

lemma plane_right (x y z : Plane) :
    planeForm x (y*z) = planeForm x y + planeForm x z := by
  unfold planeForm
  change x.toAdd.1 * (y.toAdd.1 + z.toAdd.1) + x.toAdd.1 * (y.toAdd.2 + z.toAdd.2) +
    x.toAdd.2 * (y.toAdd.2 + z.toAdd.2) = _
  ring

lemma plane_diag : ∀ x : Plane, x ≠ 1 → planeForm x x = 1 := by decide

variable {H : Type*} [Group H] [Fintype H]

lemma klein_pairing (P : Sylow 2 H) [IsKleinFour P]
    (hn : normalizer (P : Set H) ≤ centralizer (P : Set H)) :
    Nonempty (BinaryPairing H) := by
  obtain ⟨e⟩ := IsKleinFour.nonempty_mulEquiv (G₁ := P) (G₂ := Plane)
  let t := MonoidHom.transferSylow P hn
  let f : H →* Plane := e.toMonoidHom.comp t
  refine ⟨{
    b := fun x y => planeForm (f x) (f y)
    left := fun x y z => by rw [map_mul, plane_left]
    right := fun x y z => by rw [map_mul, plane_right]
    diag := ?_ }⟩
  intro x hx hne
  apply plane_diag
  intro he
  have hx' : x ∈ t.ker := MonoidHom.mem_ker.mpr (e.injective (he.trans (map_one e).symm))
  let u : t.ker := ⟨x, hx'⟩
  have hu : orderOf u = 2 := orderOf_eq_prime_iff.mpr
    ⟨Subtype.ext hx, fun h => hne (congrArg t.ker.subtype h)⟩
  have hd := orderOf_dvd_natCard u
  rw [hu] at hd
  exact MonoidHom.not_dvd_card_ker_transferSylow P hn hd

omit [Fintype H] in
lemma klein_of_four (P : Sylow 2 H) (hc : Nat.card P = 4) (hs : ∀ x : P, x^2 = 1) :
    IsKleinFour P := by
  haveI : Nontrivial P := not_subsingleton_iff_nontrivial.mp (fun h => by
    have he : Nat.card P = 1 := Nat.card_eq_one_iff_unique.mpr ⟨h, inferInstance⟩
    omega)
  exact ⟨hc, (Monoid.exponent_eq_prime_iff Nat.prime_two).mpr
    (fun x hx => orderOf_eq_prime_iff.mpr ⟨hs x, hx⟩)⟩

variable [DecidableEq H]

theorem mod_two_iff (P : Sylow 2 H) (k : ℤ) :
    PassesMod H 2 k ↔ Even k ∨ IsCyclic P ∨
      (IsKleinFour P ∧ normalizer (P : Set H) ≤ centralizer (P : Set H)) := by
  by_cases he : Even k
  · exact iff_of_true (((passes_iff P k).mpr (.inl he)).modular _) (.inl he)
  have hk := Int.not_even_iff_odd.mp he
  refine ⟨fun h => Or.inr ?_, ?_⟩
  · have h2 := (binary_iff.mpr ⟨k, hk, h⟩).necessary P
    exact h2.imp_right (fun ⟨hc, hs, hn⟩ => ⟨klein_of_four P hc hs, hn⟩)
  rintro (he' | hc | ⟨hK, hn⟩)
  · exact (he he').elim
  · exact ((passes_iff P k).mpr (.inr hc)).modular _
  · exact (klein_pairing P hn).some.passes hk

theorem binary_classification (P : Sylow 2 H) :
    BinaryPass H ↔ IsCyclic P ∨
      (IsKleinFour P ∧ normalizer (P : Set H) ≤ centralizer (P : Set H)) := by
  rw [binary_iff]
  constructor
  · rintro ⟨k, hk, h⟩
    exact ((mod_two_iff P k).mp h).resolve_left (Int.not_even_iff_odd.mpr hk)
  · intro h
    exact ⟨1, odd_one, (mod_two_iff P 1).mpr (.inr h)⟩

end CayleyGame
