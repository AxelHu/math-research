module

public import PriceWitt.Digits

/-! Character separation and leading terms from integral relations. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Witt

open PhasePrices.Polar AddMonoidAlgebra Finset

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [Fintype K] [CharP K p]

local notation "O" => WittVector p K
local notation "χ" => WittVector.teichmuller p
local notation "ρ" => WittVector.constantCoeff (p := p) (R := K)

open scoped Classical

variable {E H : Type*} [Monoid H]

omit [Fintype K] in
/-- Separate equal characters over the integral coefficient domain by eliminating
one unwanted character at a time. The index monoid may contain zeros. -/
theorem isolate (ψ : E → H →* K) (τ : H →* K) {s : Finset E}
    (v : E → Table O K) (h : ∀ t : H, ∑ i ∈ s, χ (ψ i t) • v i = 0) :
    ∑ i ∈ s with ψ i = τ, v i = 0 := by
  induction s using Finset.strongInductionOn generalizing v with
  | _ s ih =>
    by_cases hall : ∀ i ∈ s, ψ i = τ
    · rw [filter_true_of_mem hall]
      simpa using h 1
    push Not at hall
    obtain ⟨i, hi, hne⟩ := hall
    have hh : ∃ t, ψ i t ≠ τ t := by
      by_contra! h'
      exact hne (DFunLike.ext _ _ h')
    obtain ⟨t, ht⟩ := hh
    let w := fun j => (χ (ψ j t) - χ (ψ i t)) • v j
    have hw (u : H) : ∑ j ∈ s.erase i, χ (ψ j u) • w j = 0 := by
      rw [sum_erase _ (by simp [w])]
      simp only [w, sub_smul, smul_sub, sum_sub_distrib]
      simp_rw [smul_comm _ (χ (ψ i t)), ← Finset.smul_sum, h, smul_zero, sub_zero,
        smul_smul, ← map_mul]
      exact h (u*t)
    have hz := ih (s.erase i) (erase_ssubset hi) w hw
    rw [filter_erase, erase_eq_of_notMem (by simp [hne])] at hz
    have ht' : χ (τ t) - χ (ψ i t) ≠ 0 := by
      rw [sub_ne_zero]
      intro he
      apply ht
      simpa using congrArg ρ he.symm
    apply (smul_eq_zero.mp (show (χ (τ t) - χ (ψ i t)) •
      (∑ j ∈ s with ψ j = τ, v j) = 0 from ?_)).resolve_left ht'
    rw [Finset.smul_sum, ← hz]
    exact sum_congr rfl fun j hj => by dsimp only [w]; rw [(mem_filter.mp hj).2]

/-- A term is supported on a Frobenius monomial of length d. Its residue r is
quoted after removing the sign coming from the unnormalized generators. -/
def Leading (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Fintype K]
    (n d : ℕ) (x : Table (WittVector p K) K) (r : K) : Prop :=
  ∃ (y : Table (WittVector p K) K) (c : WittVector p K), HasWeight p K n d y ∧
    WittVector.constantCoeff c = (-1) ^ d * r ∧ x = c • y

variable {n d : ℕ} {x : Table (WittVector p K) K} {r : K}

omit [CharP K p] in
theorem Leading.smul (h : Leading p K n d x r) (b : O) :
    Leading p K n d (b • x) (ρ b * r) := by
  obtain ⟨y, c, hy, hc, he⟩ := h
  exact ⟨y, b*c, hy, by rw [map_mul, hc, mul_left_comm], by rw [he, smul_smul]⟩

omit [CharP K p] in
theorem Leading.prod {s : Finset E} {f : E → Table O K} {n d : E → ℕ} {r : E → K}
    (h : ∀ i ∈ s, Leading p K (n i) (d i) (f i) (r i)) :
    Leading p K (∑ i ∈ s, n i) (∑ i ∈ s, d i) (∏ i ∈ s, f i) (∏ i ∈ s, r i) := by
  unfold Leading at h
  choose! y c h using h
  refine ⟨∏ i ∈ s, y i, ∏ i ∈ s, c i, HasWeight.prod (fun i hi => (h i hi).1), ?_, ?_⟩
  · rw [map_prod, prod_congr rfl (fun i hi => (h i hi).2.1), prod_mul_distrib,
      prod_pow_eq_pow_sum]
  · rw [prod_congr rfl (fun i hi => (h i hi).2.2), Finset.prod_smul]

theorem Leading.letter {a : ℕ} (ha : Fintype.card K = p^a) (hn : n < Fintype.card K) :
    Leading p K n (digitWeight p a n) (letter p K n) (digitFactorial p a n : K)⁻¹ := by
  obtain ⟨b, hb, he⟩ := canonical_letter ha hn
  exact ⟨_, b, canonical_weight ha hn, hb, he⟩

private theorem Leading.relative {a m e : ℕ} {y : Table O K} (ha : Fintype.card K = p^a)
    (h : Leading p K n d x r) (hy : HasWeight p K m e y)
    (he : ExponentsEq K m n) (hd : e ≤ d) :
    ∃ c : O, x = c • y ∧ ρ c = if d = e then (-1)^e * r else 0 := by
  obtain ⟨z, b, hz, hb, heq⟩ := h
  obtain ⟨t, ht, hzy⟩ := HasWeight.compare ha hy hz he hd
  refine ⟨b * carry p K ^ t, by rw [heq, hzy, smul_smul], ?_⟩
  rw [map_mul, map_pow, carry_residue]
  by_cases ht0 : t = 0
  · simp [ht0] at ht
    simp [ht0, hb, ht]
  · have hne : d ≠ e :=
      ne_of_gt (ht.symm ▸ Nat.lt_add_of_pos_right
        (Nat.mul_pos (Nat.sub_pos_of_lt hp.out.one_lt) (Nat.pos_of_ne_zero ht0)))
    rw [ite_eq_right hne, zero_pow ht0, mul_zero]

/-- On one character line, reducing an integral relation preserves exactly
the terms of minimum permitted length. An empty minimum is allowed. -/
theorem leading_relation {a : ℕ} (ha : Fintype.card K = p^a) {s : Finset E}
    {f : E → Table O K} {n d : E → ℕ} {r : E → K} {l : ℕ}
    (h : ∀ i ∈ s, Leading p K (n i) (d i) (f i) (r i))
    (he : ∀ i ∈ s, ∀ j ∈ s, ExponentsEq K (n i) (n j))
    (hl : ∀ i ∈ s, l ≤ d i) (hz : ∑ i ∈ s, f i = 0) :
    ∑ i ∈ s with d i = l, r i = 0 := by
  by_cases hne : (s.filter fun i => d i = l).Nonempty
  · obtain ⟨i, hi⟩ := hne
    obtain ⟨hi, hdi⟩ := mem_filter.mp hi
    obtain ⟨y, _, hy, _⟩ := h i hi
    rw [hdi] at hy
    choose! c hc using fun j hj => (h j hj).relative ha hy (he i hi j hj) (hl j hj)
    rw [sum_congr rfl (fun j hj => (hc j hj).1), ← sum_smul] at hz
    have hsum := congrArg ρ ((smul_eq_zero.mp hz).resolve_right hy.ne_zero)
    rw [map_sum, map_zero, sum_congr rfl (fun j hj => (hc j hj).2), ← sum_filter,
      ← Finset.mul_sum] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]

end PhasePrices.Witt
