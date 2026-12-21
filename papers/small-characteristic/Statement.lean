import SmallCharacteristic

/-! Statements checked against the library, including the target value at infinity. -/
open SmallCharacteristic

section Cubic

open Polynomial
variable {K F : Type*} [Field K] [Field F] [Fintype F] {s : ℕ}

example [Infinite K] [IsAlgClosed K]
    {p a : ℕ} [ExpChar K p] [PerfectRing K p]
    (hs : s = p ^ a) (hs3 : 3 ≤ s)
    (ι : F →+* K) (hcard : Fintype.card F = s ^ 3)
    {A B : K[X]} (hcop : IsCoprime A B)
    (hdeg : max A.natDegree B.natDegree = 1 + s * (s - 1))
    (hv : ∀ x, (eval (ι x) A) ^ (s + 1) = (eval (ι x) B) ^ (s + 1))
    (hi : A.coeff (1 + s * (s - 1)) ^ (s + 1) =
      B.coeff (1 + s * (s - 1)) ^ (s + 1)) :
    ∃ x : K, ∃ L : K[X], (L = 1 ∨ ∃ y : K, x ≠ y ∧ L = X - C y) ∧ ∃ b c e f : K,
      b * f - e * c ≠ 0 ∧
      A = C b * (X - C x) ^ (1 + s * (s - 1)) + C c * L ^ (1 + s * (s - 1)) ∧
      B = C e * (X - C x) ^ (1 + s * (s - 1)) + C f * L ^ (1 + s * (s - 1)) :=
  Inverse.cubic_fiber_values hs hs3 ι hcard hcop hdeg hv hi

end Cubic

section Triples

open SmallCharacteristic.Signatures
variable {p h a b c : ℕ}

example {i j k u v w : ℕ}
    (hp : p.Prime) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcp : c < p)
    (hu : a * u ≤ h) (hv : b * v ≤ h) (hw : c * w ≤ h)
    (hrh : h + 2 ≤ u + v + w)
    (hi : a * (i + 1) ≡ 1 [MOD p]) (hj : b * (j + 1) ≡ 1 [MOD p])
    (hk : c * (k + 1) ≡ 1 [MOD p]) (hs : p ∣ i + j + k)
    (hip : i < p) (hjp : j < p) (hkp : k < p) :
    Allowed p a b c ∧ i = (p + 1) / a - 1 ∧ j = (p + 1) / b - 1 ∧
      k = (p + 1) / c - 1 :=
  from_fibers hp ha hab hbc hcp hu hv hw hrh hi hj hk hs hip hjp hkp

end Triples

section Trace

open Submodule Module Matrix SmallCharacteristic.MatrixOrbit
variable {K ι : Type*} [Field K]

example [Fintype ι] {P : ι → Mat K} {π : ℕ}
    (hπ : 3 ≤ π) (hc : Fintype.card ι = π + 1)
    (mult : ∀ i j, ∃ k, ∃ c : K, P i * P j = c • P k)
    (unit : (1 : Mat K) ∈ span K (Set.range P))
    (diag : ∃ i, P i 0 1 = 0 ∧ P i 1 0 = 0 ∧ P i 0 0 ≠ P i 1 1)
    (upper : ∃ i, P i 0 1 ≠ 0)
    (lower : ∃ i, P i 1 0 ≠ 0)
    (hnz : ∀ i, P i ≠ 0)
    (hdist : ∀ i j, i ≠ j → P i ∉ K ∙ P j)
    (E : Mat K ≃ₗ[K] Mat K)
    {τ : Type*} [Fintype τ] (B : Basis τ K (Mat K)) (w : ι → K)
    (moments : ∀ j : Fin (π - 2) → τ,
      ∑ i, w i * ∏ a, B.coord (j a) (E (P i)) = 0) : w = 0 :=
  orbit_trace hπ hc mult unit diag upper lower hnz hdist E B w moments

end Trace

open SmallCharacteristic.Quotients

example : certify 11 5 6 [1, 3, 8, 0, 0] rows11 = true := table11
example : certify 23 6 11 [1, 9, 8, 6, 0] rows23 = true := table23
example : certify 59 2 28 [1, 15, 20, 0, 24] rows59 = true := table59
