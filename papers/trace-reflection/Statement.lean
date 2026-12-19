import TraceReflection

-- These statements separate the assumptions obtained from geometry and
-- from the rank calculation from the consequences checked in Lean.
open Module Matrix TraceReflection

example {K : Type*} [Field K] [CharZero K] {I J : Type*} [Fintype J]
    {p r : ℕ} (A : Matrix I J ℤ) (s : Fin r → I) (t : Fin r → J)
    (h : ((Int.castRingHom (ZMod p)).mapMatrix (A.submatrix s t)).det ≠ 0) :
    r ≤ (A.map (Int.castRingHom K)).rank := rank_witness A s t h

example {K V I : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (P : Submodule K V) (A B : I → V) (h : ∀ i, A i - (2 : K) • B i ∈ P) :
    P ⊔ Submodule.span K (Set.range A) = P ⊔ Submodule.span K (Set.range B) :=
  adjusted_span P A B (fun _ => 2) (fun _ => two_ne_zero) h

example {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (R L : Submodule K V) (H : ℕ → ℕ)
    (base : finrank K R = 1119456)
    (bound : 1139930 ≤ finrank K (R ⊔ L : Submodule K V))
    (upper : H 24 + finrank K (L.map R.mkQ) ≤ 20475) (survives : H 24 ≠ 0)
    (early : ∀ q < 24, H q = ∑ i ∈ Finset.range (q + 1),
      Nat.choose 28 i * Nat.choose (45-q-i) (q-i)) :
    H 24 = 1 ∧ (∑ q ∈ Finset.range 25, H q) = 15771484507251 :=
  nonic_length R L H base bound upper (Nat.pos_of_ne_zero survives) early

example (G b q : ℕ) (h : b + 1 = 2*q) :
    coefficient G b q = G.choose q := last_coefficient G b q h

example : (∑ q ∈ Finset.range 24, coefficient 28 45 q) = 15771484507250 :=
  nonic_prefix
