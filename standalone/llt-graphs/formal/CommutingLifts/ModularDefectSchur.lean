module
public import CommutingLifts.ModularDefectRepresentation
public import CommutingLifts.CumulantsExtraction

/-!
# Vandermonde extraction on actual weighted word inventories
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Cumulants Cumulants.Alternant Polynomial

namespace Board

variable {V : Type*} [LinearOrder V] [Fintype V] {m : ℕ} (lam : Fin m → ℕ)


def words (W : Board V) (u : V → Fin m) : ℤ[X] :=
  weights (W.deg (Stock.inventory u))

def schur (W : Board V) : ℤ[X] := extract lam (words W)

variable (f g : (V → Fin m) → ℤ[X])

omit [LinearOrder V] in
theorem subtract :
    extract lam (fun u => f u - g u) = extract lam f - extract lam g := by
  unfold extract
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro σ _
  unfold readout
  split <;> simp [smul_sub]

omit [LinearOrder V] in
theorem scalar (p : ℤ[X]) :
    extract lam (fun u => p * f u) = p * extract lam f :=
  (map_extract lam f (AddMonoidHom.mulLeft p)).symm

omit [LinearOrder V] in
theorem series (t : ℕ → (V → Fin m) → ℕ) (N : ℕ) :
    extract lam (fun u => trunc (fun k => t k u) N) =
      ∑ k ∈ range N, ((extract lam (fun u => (t k u : ℤ)) : ℤ) : ℤ[X]) * X ^ k := by
  unfold trunc
  rw [sum_extract lam _ (fun k u => (t k u : ℤ[X]) * X ^ k)]
  apply sum_congr rfl
  intro k _
  let L := (AddMonoidHom.mulRight (X ^ k : ℤ[X])).comp (Int.castRingHom ℤ[X]).toAddMonoidHom
  simpa [L] using (map_extract lam (fun u => (t k u : ℤ)) L).symm

namespace Trial

variable {K : Type*} [Field K] [CharZero K] {W : Board V} {a b j : V} (S : Trial K W a b j)

def multiplicity (k : ℕ) : ℤ := extract lam (Alternant.rank (S.rep k))

variable {lam}

theorem nonnegative (ha : Antitone lam) (k : ℕ) :
    0 ≤ S.multiplicity lam k :=
  Alternant.schur (S.rep k) ha

theorem expanded :
    (1+X) * (W.middle b j).schur lam - X * W.schur lam - (W.endBoard a b j).schur lam =
      (X-1)^2 * ∑ k ∈ range (size W a b j), (S.multiplicity lam k : ℤ[X]) * X ^ k := by
  have e (u : V → Fin m) :
      (1+X)*words (W.middle b j) u - X*words W u - words (W.endBoard a b j) u =
      (X-1)^2 * trunc (fun k => finrank K (S.excess (Stock.inventory u) k)) (size W a b j) :=
    S.word_identity (Stock.inventory u)
  unfold schur
  rw [← scalar,← scalar,← subtract,← subtract]
  simp_rw [e]
  rw [scalar,series lam (fun k u => finrank K (S.excess (Stock.inventory u) k))]
  simp_rw [← S.rank]
  rfl

include S in
theorem positive (ha : Antitone lam) : Alternant.Positive 2
    ((1+X) * (W.middle b j).schur lam - X * W.schur lam - (W.endBoard a b j).schur lam) := by
  rw [S.expanded]
  refine ⟨∑ k ∈ range (size W a b j), C (S.multiplicity lam k).toNat * X ^ k, ?_⟩
  rw [Polynomial.map_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  change C ((S.multiplicity lam k).toNat : ℤ) * X ^ k = _
  rw [Int.toNat_of_nonneg (S.nonnegative ha k)]
  congr 1

end Trial

end Board

end ModularDefect

end
end CommutingLifts
