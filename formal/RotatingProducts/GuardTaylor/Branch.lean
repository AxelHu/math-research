import RotatingProducts.GuardTaylor.Multiplication

/-! Produce the determinant certificate from cleared basis data. The
generic coefficient field and the field of a specialized branch can be
different. No independence over the second field is assumed. -/

noncomputable section

namespace GuardTaylor

open Finset Matrix MvPolynomial

variable {σ K L F ι : Type*} [Field K] [Field F] [Field L] [Fintype ι] [DecidableEq ι]

def branchMap (φ : K →+* L) (ξ : σ → L) : MvPolynomial σ K →+* MvPowerSeries σ L :=
  (expansion ξ).comp (MvPolynomial.map φ)

/-- One polynomial table of cleared structure constants, read first
in the generic field F and then on a formal branch over L. -/
structure BasisData (ι K F : Type*) [Fintype ι] [Field K] [Field F]
    (ξ : σ → L) (D : ℕ) where
  T : ι → ι → ι → MvPolynomial σ K
  height : ∀ i j k, (T i j k).totalDegree ≤ D
  generic : MvPolynomial σ K →+* F
  basis : ι → F
  independent : ∀ w : ι → MvPolynomial σ K, (∑ i, basis i * generic (w i)) = 0 → w = 0
  b : F
  b_ne : b ≠ 0
  law : ∀ k j, ∑ i, basis i * generic (T k i j) = b * basis k * basis j
  extend : K →+* L
  branch : ι → MvPowerSeries σ L
  e : ι
  unit : branch e = 1
  scalar : MvPowerSeries σ L
  branch_law : ∀ k j, ∑ i, branch i * branchMap extend ξ (T k i j) =
    scalar * branch k * branch j

variable {ξ : σ → L} {D H : ℕ} {z : MvPowerSeries σ L}

/-- A nonzero vector of numerator polynomials with degree at most H.
The identity on the selected branch permits a further denominator p. -/
def BasisData.certificate (t : BasisData ι K F ξ D)
    (a : ι → MvPolynomial σ K) (ha : a ≠ 0) (hH : ∀ i, (a i).totalDegree ≤ H)
    (p : MvPowerSeries σ L) (value : (∑ i, t.branch i * branchMap t.extend ξ (a i)) = z * p) :
    Certificate ι ξ (H + D) z where
  M := (MvPolynomial.map t.extend).mapMatrix (multiplyBy t.T a)
  nonzero := by
    have hn := multiplication_nonzero t.generic t.T a t.basis t.b t.independent t.law t.b_ne ha
    rw [← RingHom.map_det]
    intro h
    exact hn (MvPolynomial.map_injective t.extend t.extend.injective (h.trans (map_zero _).symm))
  height := by
    intro i j
    apply le_trans _ (multiplication_height t.T a hH t.height i j)
    exact Finset.sup_mono (support_map_subset t.extend ((multiplyBy t.T a) i j))
  v := t.branch
  u := (t.scalar * p) • t.branch
  e := t.e
  unit := t.unit
  row := by
    have h := basis_row (branchMap t.extend ξ) t.T a t.branch t.scalar t.branch_law
    rw [value, mul_left_comm t.scalar z p, SemigroupAction.mul_smul] at h
    exact h

theorem BasisData.degree (t : BasisData ι K F ξ D)
    (a : ι → MvPolynomial σ K) (ha : a ≠ 0) (hH : ∀ i, (a i).totalDegree ≤ H)
    (p : MvPowerSeries σ L) (value : (∑ i, t.branch i * branchMap t.extend ξ (a i)) = z * p)
    {s : ℕ} (hz : Below s z) : s ≤ Fintype.card ι * (H + D) :=
  (t.certificate a ha hH p value).order_bound hz

end GuardTaylor
