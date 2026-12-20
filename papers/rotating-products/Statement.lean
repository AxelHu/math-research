import RotatingProducts

/-! An independent formulation of the conclusion. The given factorizations
use inverse basis pairs. The assumptions on exterior vectors are specified
by their evaluations on tuples of rows of the two inverse matrices. -/

noncomputable section

namespace RotatingProductsStatement

open Finset

variable {𝕜 : Type*} [NormedField 𝕜] {n : ℕ}

abbrev Mat (𝕜 : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) 𝕜

def small (C : ℝ) (T : Mat 𝕜 n) := ∀ i j, ‖T i j‖ ≤ C

def forward (A : RotatingProducts.Chart 𝕜 n) :=
  A.Q * Matrix.diagonal A.d * A.P'

def backward (A : RotatingProducts.Chart 𝕜 n) :=
  A.P * Matrix.diagonal (fun i => (A.d i)⁻¹) * A.Q'

def size (A : RotatingProducts.Chart 𝕜 n) (l : ℕ) :=
  ∏ i ∈ univ.filter (fun i : Fin n => i.val < l), ‖A.d i‖

theorem lemma_3_1 (n : ℕ) (C : ℝ) (hc : 1 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ {𝕜 : Type*} [NormedField 𝕜]
        (A B : RotatingProducts.Chart 𝕜 n),
      small C A.P → small C A.P' → small C A.Q → small C A.Q' →
      small C B.P → small C B.P' → small C B.Q → small C B.Q' →
      (∀ l, l ≤ n → size A l ≤ C * size B l ∧ size B l ≤ C * size A l) →
      (∀ k : Fin n, (∃ j, k < j) → (∀ j, k < j → C * ‖A.d j‖ < ‖A.d k‖) →
        ∃ (v : (Fin n → 𝕜) [⋀^Fin (k.val + 1)]→ₗ[𝕜] 𝕜)
          (I : Fin (k.val + 1) → Fin n),
          let u := v fun t => (1 : Mat 𝕜 n) (I t)
          u ≠ 0 ∧
          (∀ J : Fin (k.val + 1) → Fin n,
            ‖v (fun t => backward A (J t))‖ * size A (k.val + 1) ≤ C * ‖u‖) ∧
          (∀ J : Fin (k.val + 1) → Fin n,
            ‖v (fun t => backward B (J t))‖ * size B (k.val + 1) ≤ C * ‖u‖)) →
      small D (backward B * forward A) := by
  obtain ⟨D, hD, h⟩ := RotatingProducts.uniform_quotient n C hc
  refine ⟨D, hD, ?_⟩
  intro 𝕜 inst A B ha ha' hb hb' hc₁ hc₂ hc₃ hc₄ hsize htest
  exact h A B ⟨ha, ha', hb, hb'⟩ ⟨hc₁, hc₂, hc₃, hc₄⟩ hsize htest

theorem actual_inverse (A : RotatingProducts.Chart 𝕜 n) :
    backward A * forward A = 1 ∧ forward A * backward A = 1 :=
  ⟨A.inverse_matrix, A.matrix_inverse⟩

end RotatingProductsStatement

end

/-! Independent reading of the matrix-only estimate. A profile
satisfies the two explicit inequalities against minors. -/

noncomputable section

namespace PivotChartsStatement

variable {K : Type*} [NormedField K] {n : ℕ} {C : ℝ}

abbrev Mat (K : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) K

def fits (A : Mat K n) (f : ℕ → ℝ) (C : ℝ) : Prop :=
  f 0 = 1 ∧ ∀ k : Fin n,
    (∀ I J : Fin (k.val+1) → Fin n, ‖(A.submatrix I J).det‖ ≤ C * f (k.val+1)) ∧
    ∃ I J : Fin (k.val+1) → Fin n, f (k.val+1) ≤ C * ‖(A.submatrix I J).det‖

theorem related {A : Mat K n} {f : ℕ → ℝ} (hc : 1 ≤ C) (h : fits A f C) :
    PivotCharts.Related n C (PivotCharts.exteriorSize A) f := by
  intro l hl
  cases l with
  | zero => simp [PivotCharts.exteriorSize, h.1, hc]
  | succ i =>
    let k : Fin n := ⟨i,hl⟩
    obtain ⟨all, I, J, lower⟩ := h.2 k
    exact ⟨PivotCharts.MinorBound.size_le (k := k) all,
      lower.trans (mul_le_mul_of_nonneg_left ((PivotCharts.size_spec A k).1 I J)
        (zero_le_one.trans hc))⟩

/-- The hypotheses involve only the two input matrices, their minors
and evaluations of the witnesses on tuples of inverse rows. -/
theorem lemma_3_1_matrices (n : ℕ) (C : ℝ) (hc : 1 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ {K : Type*} [NormedField K] (A B : Mat K n) (f g : ℕ → ℝ),
      A.det ≠ 0 → B.det ≠ 0 → fits A f C → fits B g C →
      (∀ l, l ≤ n → f l ≤ C * g l ∧ g l ≤ C * f l) →
      (∀ k : Fin n, k.val + 2 ≤ n →
        C * (f k.val * f (k.val+2)) < f (k.val+1) ^ 2 →
        ∃ (v : (Fin n → K) [⋀^Fin (k.val+1)]→ₗ[K] K)
          (I : Fin (k.val+1) → Fin n),
          let u := v fun t => (1 : Mat K n) (I t)
          u ≠ 0 ∧
          (∀ J : Fin (k.val+1) → Fin n,
            ‖v (fun t => A⁻¹ (J t))‖ * f (k.val+1) ≤ C * ‖u‖) ∧
          (∀ J : Fin (k.val+1) → Fin n,
            ‖v (fun t => B⁻¹ (J t))‖ * g (k.val+1) ≤ C * ‖u‖)) →
        ∀ i j, ‖(B⁻¹ * A) i j‖ ≤ D := by
  obtain ⟨D,hD,h⟩ := PivotCharts.profile_quotient n C hc
  refine ⟨D,hD,?_⟩
  intro K inst A B f g ha hb hA hB comp out
  exact h A B f g ha hb (related hc hA) (related hc hB) comp out

end PivotChartsStatement

end

/-! Independent reading of the quantitative first-difference theorem.
The input table T uses one cleared denominator. The variables before
extension and after choosing a branch can have different fields. -/

noncomputable section

namespace GuardTaylorStatement

open GuardTaylor Finset Matrix

variable {σ K L F ι β : Type*} [Field K] [Field L] [Field F]
    [Fintype σ] [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    {D H N i₀ : ℕ}

theorem first_difference_check
    (ξ : σ → L) (ψ : MvPolynomial σ K →+* F) (φ : K →+* L)
    (T : ι → ι → ι → MvPolynomial σ K)
    (hD : ∀ i j k, (T i j k).totalDegree ≤ D)
    (v : ι → F) (b : F) (hb : b ≠ 0)
    (hind : ∀ w : ι → MvPolynomial σ K, (∑ i, v i * ψ (w i)) = 0 → w = 0)
    (hlaw : ∀ k j, ∑ i, v i * ψ (T k i j) = b * v k * v j)
    (u : ι → MvPowerSeries σ L) (e : ι) (hu : u e = 1)
    (c : MvPowerSeries σ L)
    (hbranch : ∀ k j, ∑ i, u i * branchMap φ ξ (T k i j) = c * u k * u j)
    (a : ι → MvPolynomial σ K) (ha : a ≠ 0)
    (hH : ∀ i m, (a i).degreeOf m ≤ H)
    (A : ℕ → Matrix β β (MvPowerSeries σ L))
    (Δ : ℕ → β → MvPowerSeries σ L)
    (hi : i₀ < N) (hfirst : ∀ i, i < i₀ → Δ i = 0)
    (r₀ : β) (p : MvPowerSeries σ L)
    (hvalue : (∑ i, u i * branchMap φ ξ (a i)) = (A i₀ *ᵥ Δ i₀) r₀ * p)
    (hinv : ∀ i, i < N → ∃ B, B * A i = 1) (hend : state A Δ N = 0) :
    Δ i₀ ≠ 0 ∧ ∃ (d : σ →₀ ℕ) (j : ℕ) (r : β),
      Finsupp.degree d ≤ Fintype.card ι * (Fintype.card σ * H + D) ∧
      i₀ ≤ j ∧ j < N ∧
      (∀ i, i < N → ∀ b t, Finsupp.degree t < Finsupp.degree d →
        MvPowerSeries.coeff t (Δ i b) = 0) ∧
      (∀ i, i ≤ N → ∀ b, MvPowerSeries.coeff d (state A Δ i b) =
        state (center A) (extract d Δ) i b) ∧
      ∀ {E : Type*} [Field E] (ρ : L →+* E),
        let G := fun i => (center A i).map ρ
        let y := fun i b => ρ (MvPowerSeries.coeff d (Δ i b))
        (∀ i, i < j → y i = 0) ∧ y j ≠ 0 ∧
        state G y (j+1) = G j *ᵥ y j ∧
        state G y (j+1) r ≠ 0 ∧ state G y N = 0 := by
  let table : BasisData ι K F ξ D :=
    ⟨T, hD, ψ, v, hind, b, hb, hlaw, φ, u, e, hu, c, hbranch⟩
  obtain ⟨hn, d, j, r, hs, _, coeffs, hall⟩ :=
    first_difference table a ha hH hi hfirst r₀ p hvalue hinv hend
  refine ⟨hn, d, j, r, hs.degree, hs.above, hs.index, hs.lower, ?_, ?_⟩
  · intro i h b'
    exact congrFun (coeffs i h) b'
  intro E inst ρ
  obtain ⟨hsel, hs', hn', he⟩ := hall ρ
  have first := hsel.first
  have witness := hsel.witness
  rw [extract_map] at first witness hs' hn' he
  exact ⟨first, witness, hs', hn', he⟩

end GuardTaylorStatement

end

/-! Only actual minors and inverse rows occur in this statement. -/

noncomputable section

namespace ExteriorConverseStatement

open PivotCharts

abbrev Mat (K : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) K

variable {K : Type*} [NormedField K] {n : ℕ}

def compatible (C : ℝ) (A B : Mat K n) :=
  (∀ l, l ≤ n → exteriorSize A l ≤ C * exteriorSize B l ∧
    exteriorSize B l ≤ C * exteriorSize A l) ∧
  (∀ k : Fin n, k.val+2 ≤ n →
    C * (exteriorSize A k.val * exteriorSize A (k.val+2)) <
      exteriorSize A (k.val+1) ^ 2 →
    ∃ (v : (Fin n → K) [⋀^Fin (k.val+1)]→ₗ[K] K) (I : Fin (k.val+1) → Fin n),
    let u := v fun t => (1 : Mat K n) (I t)
    u ≠ 0 ∧
      (∀ J : Fin (k.val+1) → Fin n,
        ‖v (fun t => A⁻¹ (J t))‖ * exteriorSize A (k.val+1) ≤ C * ‖u‖) ∧
      (∀ J : Fin (k.val+1) → Fin n,
        ‖v (fun t => B⁻¹ (J t))‖ * exteriorSize B (k.val+1) ≤ C * ‖u‖))

theorem simultaneous_flag (n : ℕ) (C : ℝ) (hc : 1 ≤ C) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {K : Type*} [NormedField K] (A : Mat K n),
      A.det ≠ 0 → ∃ Q : Mat K n, Q.det ≠ 0 ∧
        (∀ i j, ‖Q i j‖ ≤ n.factorial) ∧ (∀ i j, ‖Q⁻¹ i j‖ ≤ n.factorial) ∧
        ∀ k : Fin n, ∃ I : Fin (k.val+1) → Fin n,
          let J := Fin.castLE (show k.val+1 ≤ n from k.isLt)
          let u := (Q.submatrix I J).det
          u ≠ 0 ∧
            (∀ T : Fin (k.val+1) → Fin n,
              ‖((A⁻¹ * Q).submatrix T J).det‖ * exteriorSize A (k.val+1) ≤ L * ‖u‖) ∧
            ∀ B : Mat K n, B.det ≠ 0 → compatible C A B →
              ∀ T : Fin (k.val+1) → Fin n,
                ‖((B⁻¹ * Q).submatrix T J).det‖ * exteriorSize B (k.val+1) ≤ L * ‖u‖ := by
  obtain ⟨L,hL,h⟩ := ExteriorConverse.upgrade n C hc
  refine ⟨L,hL,?_⟩
  intro K inst A ha
  obtain ⟨Q,hQ,ha,hb,hk⟩ := h A ha
  refine ⟨Q,hQ,ha,hb,?_⟩
  intro k
  obtain ⟨I,hI,hA,hB⟩ := hk k
  rw [ExteriorConverse.column_coeff, one_mul] at hI hA hB
  exact ⟨I,hI,hA,fun B hdet hm => hB B hdet hm.1 hm.2⟩

end ExteriorConverseStatement
