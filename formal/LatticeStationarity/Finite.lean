import LatticeStationarity.Digits

/-! Clear the denominators of the whole digit list just once. A
cancellation is integral at every finite place after this scaling. -/

noncomputable section

namespace LatticeStationarity

open NumberField Finset

variable {K : Type*} [Field K] [NumberField K] {β z : K} {n g : ℕ}
  {a : ℕ → K} {S : Finset K}

theorem ultra (v : FinitePlace K) (x y : K) :
    v (x + y) ≤ max (v x) (v y) := by
  simp only [← FinitePlace.norm_embedding_eq v, FinitePlace.norm_embedding]
  exact NumberField.HeightOneSpectrum.adicAbv_add_le_max K v.maximalIdeal x y

theorem finite_expansion (v : FinitePlace K) (hv : v β ≤ 1)
    (ha : ∀ i < n, v (a i) ≤ 1) : v (expansion β a n) ≤ 1 := by
  induction n with
  | zero => simp [expansion]
  | succ i ih =>
    unfold expansion
    rw [sum_range_succ]
    refine (ultra v _ _).trans (max_le (ih fun j hj => ha j (Nat.lt_succ_of_lt hj)) ?_)
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right (v.1.nonneg _) (pow_le_one₀ (v.1.nonneg _) hv)).trans
      (ha i (Nat.lt_succ_self _))

def IntegralDigits (S : Finset K) : Prop :=
  ∀ v : FinitePlace K, ∀ s ∈ S, v s ≤ 1

theorem clear_denominators (S : Finset K) [DecidableEq K] :
    ∃ d : K, d ≠ 0 ∧ IntegralDigits (S.image (fun s => d*s)) := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (𝓞 K)) S
  refine ⟨algebraMap (𝓞 K) K d, ?_, ?_⟩
  · exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
      (nonZeroDivisors.ne_zero d.property)
  intro v s hs
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
  obtain ⟨a,ha⟩ := hd t ht
  rw [Algebra.smul_def] at ha
  rw [← ha, ← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one K v.maximalIdeal a

theorem Cancellation.integral (h : Cancellation S β n g z) (hi : IntegralDigits S)
    (v : FinitePlace K) : v z ≤ 1 := by
  rcases le_total 1 (v β) with hv|hv
  · obtain ⟨a,ha,he⟩ := h.left
    rw [he]
    exact finite_expansion v (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hv)
      (fun i h => hi v _ (ha i h))
  obtain ⟨m,a,ha,he⟩ := h.right
  have hn : v (-z) = v z := v.1.map_neg _
  rw [← hn, he, map_mul, map_pow]
  exact (mul_le_of_le_one_left (v.1.nonneg _) (pow_le_one₀ (v.1.nonneg _) hv)).trans
    (finite_expansion v hv (fun i h => hi v _ (ha i h)))

theorem Cancellation.finite_product (h : Cancellation S β n g z) (hi : IntegralDigits S)
    (hz : z ≠ 0) : (∏ᶠ v : FinitePlace K, v z) ≤ 1 := by
  simpa only [finprod_one] using finprod_le_finprod
    (FinitePlace.hasFiniteMulSupport hz) (fun v => v.1.nonneg _)
    Function.hasFiniteMulSupport_one (h.integral hi)

end LatticeStationarity
