import CayleyGame.Normalizer

/-!
# The mod-four test and the exceptional mod-two case

The mod-four lift forces the skew form to vanish on involutions after
reduction. In characteristic two, nonvanishing polarizations on the
Klein group leave one possible noncyclic Sylow type.
-/

namespace CayleyGame

open Subgroup

lemma reduce_four (x : ZMod 4) (h : x+x = 0) :
    ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x = 0 := by
  have he : ∀ t : ZMod 4, t+t = 0 → t = 0 ∨ t = 2 := by decide
  rcases he x h with rfl | rfl
  · exact map_zero _
  · rw [map_ofNat]
    decide

variable {H : Type*} [Group H] [Fintype H] [DecidableEq H]

theorem BinaryPass.necessary (pass : BinaryPass H) (P : Sylow 2 H) :
    IsCyclic P ∨ (Nat.card P = 4 ∧ (∀ x : P, x^2 = 1) ∧
      normalizer (P : Set H) ≤ centralizer (P : Set H)) := by
  obtain ⟨k, hk, v, _, hc, ht⟩ := binary_iff.mp pass
  obtain ⟨b, _⟩ := Normalized.binary (m := 2) hc ht hk (by decide)
  by_cases hn : IsCyclic P
  · exact Or.inl hn
  let br := b.restrict (P : Subgroup H)
  letI : IsMulCommutative P := br.commutative P.2
  letI : CommGroup P := CommGroup.ofIsMulCommutative
  exact Or.inr ⟨br.card_four P.2 hn, br.square_one P.2 hn, b.normalizer_le P hn⟩

theorem mod_four_iff (P : Sylow 2 H) (k : ℤ) :
    PassesMod H 4 k ↔ Even k ∨ IsCyclic P := by
  refine ⟨?_, fun h => ((passes_iff P k).mpr h).modular _⟩
  intro h
  by_cases he : Even k
  · exact Or.inl he
  right
  obtain ⟨v, _, hc, ht⟩ := h
  obtain ⟨b, hb⟩ := Normalized.binary (m := 4) hc ht (Int.not_even_iff_odd.mp he) (by decide)
  let br := b.restrict (P : Subgroup H)
  letI : IsMulCommutative P := br.commutative P.2
  letI : CommGroup P := CommGroup.ofIsMulCommutative
  by_contra hn
  obtain ⟨x, y, hx, nx, hy, ny, ne⟩ := two_distinct P.2 hn
  have hs := br.polar hx nx hy ny ne
  let a := (Normalized.law (m := 4) hc ht).pull (P : Subgroup H).subtype
  have h0 := reduce_four _ (a.double_skew hx y)
  change (b.toArrayLaw.pull (P : Subgroup H).subtype).skew x y = 1 at hs
  rw [hb] at hs
  rw [ArrayLaw.skew, map_sub] at h0
  exact zero_ne_one (h0.symm.trans hs)

end CayleyGame
