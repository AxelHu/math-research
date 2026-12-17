import SidonPeaks

/-! Selected external statements. The construction of the finite fields,
selection of large layers and asymptotics remain manuscript proofs. -/

namespace SidonPeaksChecks
open SidonPeaks Polynomial

variable {E : Type*} [Field E]

theorem odd_layer (L : Subfield E) {a u v w z : E} (ha : a ∉ L)
    (hu : u ∈ L) (hv : v ∈ L) (hw : w ∈ L) (hz : z ∈ L)
    (h : (a + u) * (a + v) = (a + w) * (a + z)) :
    (u = w ∧ v = z) ∨ (u = z ∧ v = w) :=
  affine_sidon L ha hu hv hw hz h

section
variable {K : Type*} [Field K] [Algebra K E]

theorem even_layer {a β : E} (ha : (minpoly K a).natDegree = 2)
    (hb : (minpoly K β).natDegree = 3)
    {P R U V : K[X]} (p : P.Monic) (r : R.Monic)
    (u : U.Monic) (v : V.Monic) (pi : Irreducible P)
    (dp : P.natDegree = 2) (dr : R.natDegree = 2)
    (du : U.natDegree = 2) (dv : V.natDegree = 2)
    (c : K) (ev₁ : aeval β (P * R) = algebraMap K E c * aeval β (U * V))
    (ev₂ : aeval a (P * R) = algebraMap K E c * aeval a (U * V)) :
    (P = U ∧ R = V) ∨ (P = V ∧ R = U) :=
  quadratic_sidon ha hb p r u v pi dp dr du dv c ev₁ ev₂

theorem old_end {a : E} (ha : (minpoly K a).natDegree = 2)
    {P R : K[X]} (p : P.Monic) (r : R.Monic)
    (dp : P.natDegree = 2) (dr : R.natDegree = 2)
    (c : K) (ev : aeval a P = algebraMap K E c * aeval a R) :
    P - C c * R = C (1 - c) * minpoly K a :=
  through_minpoly ha p r dp dr c ev

end

/-- A raw bound from collisions, without projective classes in the hypotheses.
The t labels represent the classes of R(a); w is the scale factor. -/
theorem new_end {K L : Subfield E} (hkl : K ≤ L) [Fintype K]
    {I T : Type*} [Fintype I] [Fintype T] (a β : E) (ha : a ∉ L)
    (tag : T → E) (u : I → E) (hu : ∀ i, u i ∈ L) (inj : Function.Injective u)
    (bad : ∀ i, ∃ t : T, ∃ b c d e : K, ∃ v w : E, v ∈ L ∧ u i ≠ v ∧
      quad β b c ∈ L ∧ quad β b c ≠ 0 ∧ w ∈ L ∧ w ≠ 0 ∧ tag t ≠ 0 ∧
      quad a d e = w * tag t ∧
      (a+u i)*(quad β d e * quad a b c) = (a+v)*(quad β b c * quad a d e)) :
    Fintype.card I ≤ Fintype.card T * (Fintype.card K + Fintype.card K ^ 2) :=
  chord_exclusion hkl a β ha tag u hu inj bad

theorem reverse_digits {G : Type*} [CommMonoid G] (r x y z w : ℕ → ℕ)
    (hx : ∀ i, x i < r i) (hy : ∀ i, y i < r i)
    (hz : ∀ i, z i < r i) (hw : ∀ i, w i < r i)
    (g : ℕ → G) (n i : ℕ)
    (h : encode r x n i + encode r y n i = encode r z n i + encode r w n i) :
    word g x n i * word g y n i = word g z n i * word g w n i :=
  recover r x y z w hx hy hz hw g n i h

theorem dense_suffix (B : ℕ) (m : ℤ) (hm : 0 ≤ m)
    (F : ℕ → ℤ) (start : F 0 = 0) (last : F B = m) :
    ∃ t : ℕ, t ≤ B ∧ ∀ y : ℕ, y ≤ B →
      m*y ≤ 2*(B : ℤ)*(F (min (t+y) B) - F t) :=
  suffix B m hm F start last

theorem remaining_layers (a a' b b' : ℤ) (j k l : ℕ) (hl : l ≤ k)
    (hk : k ≤ j) (e : a-a' = b-b')
    (sep : l < k → b' < b)
    (spacing : k+3 ≤ j → a ≠ a' → b-b' < |a-a'|)
    (recent : k ≤ j → j < k+3 → l < k → ∃ M : ℤ, 0 < M ∧
      (∃ n : ℤ, 16 * |a-a'-n*M| ≤ M) ∧
      (∃ i : ℤ, 3*M ≤ 8*(b-i*M) ∧ 8*(b-i*M) ≤ 5*M) ∧
      0 ≤ b' ∧ 8*b' ≤ M) : l = k :=
  residual_indices a a' b b' j k l hl hk e sep spacing recent

end SidonPeaksChecks
