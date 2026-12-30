module
public import PriceTransfer.Information
public import PriceTransfer.Physical

@[expose] public section

/-!
# Products of genuine Fourier laws with discarded slots

The label map may ignore an arbitrary residual group. Its Fourier
coefficients are still present, and are summed in square before the
two-information-set bound is applied.
-/

namespace PhasePrices.Transfer

noncomputable section
open Finset

open scoped BigOperators

variable {W R : Type*} [AddCommGroup W] [Fintype W] [AddCommGroup R] [Fintype R]

lemma spectral_disk (a : W → ℂ) (h : ∀ x, ‖a x‖ ≤ 1) :
    ∑ t, ‖fourier a t‖ ^ 2 ≤ 1 := by
  rw [parseval]
  exact expect_le univ_nonempty fun x _ => by
    simpa using pow_le_pow_left₀ (norm_nonneg _) (h x) 2

lemma spectral_small [DecidableEq (Dual W)] (a : W → ℂ) {ε : ℝ}
    (h : ∀ x, ‖a x - 1‖ ≤ ε) :
    ∑ t ∈ univ.erase 0, ‖fourier a t‖ ^ 2 ≤ ε ^ 2 := by
  classical
  let b x := a x - 1
  have he (t : Dual W) (ht : t ≠ 0) : fourier a t = fourier b t := by
    have hz := fourier_atom (0 : Dual W) t 1
    simp only [ite_eq_right ht.symm, one_mul, AddChar.zero_apply] at hz
    unfold fourier at hz
    unfold b
    simp only [fourier, sub_mul, expect_sub_distrib, hz, sub_zero]
  calc
    _ = ∑ t ∈ univ.erase 0, ‖fourier b t‖ ^ 2 := sum_congr rfl fun t ht => by
      rw [he t (mem_erase.mp ht).1]
    _ ≤ ∑ t, ‖fourier b t‖ ^ 2 := sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    _ ≤ _ := by
      rw [parseval]
      exact expect_le univ_nonempty fun x _ => pow_le_pow_left₀ (norm_nonneg _) (h x) 2

def rect (a : Dual W × Dual R) : Dual (W × R) :=
  a.1.compAddMonoidHom (.fst _ _) + a.2.compAddMonoidHom (.snd _ _)

def rectEquiv : (Dual W × Dual R) ≃ Dual (W × R) :=
  Equiv.ofBijective rect (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro a b h
      apply Prod.ext
      · apply AddChar.ext
        intro x
        have hx : a.1 x * a.2 0 = b.1 x * b.2 0 :=
          congrArg (fun t => t (x, (0 : R))) h
        simpa using hx
      · apply AddChar.ext
        intro y
        have hy : a.1 0 * a.2 y = b.1 0 * b.2 y :=
          congrArg (fun t => t ((0 : W), y)) h
        simpa using hy
    · simp [Dual, Fintype.card_prod])

lemma fourier_rect (a : W → ℂ) (b : R → ℂ) (χ : Dual W) (ψ : Dual R) :
    fourier (fun x : W × R => a x.1 * b x.2) (rectEquiv (χ, ψ)) =
      fourier a χ * fourier b ψ := by
  rw [fourier, fourier, fourier, Fintype.expect_mul_expect, ← univ_product_univ, expect_product]
  apply expect_congr rfl
  intro x _
  apply expect_congr rfl
  intro y _
  change a x * b y * (χ (-x) * ψ (-y)) = _
  ring

variable {I : Type*} [LinearOrder I] [Fintype I] {G : Type*} [Fintype G] [AddCommGroup G]
    [DecidableEq G]

def many (a : I → W → ℂ) (x : I → W) : ℂ := ∏ i, a i (x i)

def familyDual : (I → Dual W) ≃ Dual (I → W) :=
  coordinates (A := fun _ => W) (AddEquiv.refl _)

lemma fourier_many (a : I → W → ℂ) (χ : I → Dual W) :
    fourier (many a) (familyDual χ) = ∏ i, fourier (a i) (χ i) := by
  have hh (x : I → W) : familyDual χ (-x) = ∏ i, χ i (-x i) := by
    exact AddChar.sum_apply _ _ _
  simp only [fourier, Fintype.expect_eq_sum_div_card, prod_div_distrib,
    Fintype.card_pi, Nat.cast_prod, many, hh]
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib]

def puncturedDual : ((I → Dual W) × Dual R) ≃ Dual ((I → W) × R) :=
  (Equiv.prodCongr familyDual (Equiv.refl _)).trans rectEquiv

def punctured (a : I → W → ℂ) (r : R → ℂ) (x : (I → W) × R) := many a x.1 * r x.2

omit [Fintype G] [AddCommGroup G] in
theorem drop_slots (a : I → W → ℂ) (r : R → ℂ) (hr : ∀ x, ‖r x‖ ≤ 1)
    (p : Dual ((I → W) × R) → G) (q : (I → Dual W) → G)
    (hp : ∀ χ ψ, p (puncturedDual (χ, ψ)) = q χ) (v : G) :
    amplitude p (fun φ => ‖fourier (punctured a r) φ‖) v ≤
      amplitude q (fun χ => ∏ i, ‖fourier (a i) (χ i)‖) v := by
  unfold amplitude
  apply Real.sqrt_le_sqrt
  rw [sum_filter, ← Equiv.sum_comp puncturedDual, Fintype.sum_prod_type, sum_filter]
  apply sum_le_sum
  intro χ _
  have he (ψ : Dual R) :
      fourier (punctured a r) (puncturedDual (χ, ψ)) =
        (∏ i, fourier (a i) (χ i)) * fourier r ψ := by
    rw [← fourier_many]
    exact fourier_rect _ _ _ _
  by_cases h : q χ = v
  · simp only [hp, h, ite_true, he, norm_mul, norm_prod, mul_pow, ← mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) (spectral_disk r hr)
  · simp [hp, h]

/-- The Hellinger input for one level of the physical theorem, with
arbitrary bounded functions on the extra slots on each side. -/
theorem projected_fourier [DecidableEq (Dual W)] {T : Type*} [AddCommGroup T] [Fintype T]
    (a b : I → W → ℂ) (r : R → ℂ) (s : T → ℂ)
    (hr : ∀ x, ‖r x‖ ≤ 1) (hs : ∀ x, ‖s x‖ ≤ 1)
    (ha : ∀ i x, ‖a i x‖ ≤ 1) (hb : ∀ i x, ‖b i x‖ ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : Real.exp 1 * (2 * ε) ≤ 1)
    (ha' : ∀ i x, ‖a i x - 1‖ ≤ ε) (hb' : ∀ i x, ‖b i x - 1‖ ≤ ε)
    (p : Dual ((I → W) × R) → G) (q : Dual ((I → W) × T) → G)
    (π : (I → Dual W) →+ G)
    (hp : ∀ χ ψ, p (puncturedDual (χ, ψ)) = π χ)
    (hq : ∀ χ ψ, q (puncturedDual (χ, ψ)) = π χ)
    (v : G) (d : ℝ) (hd : ∀ x, π x = v → d ≤ weight x)
    {A B : Finset I} (hA : Information (univ.filter (fun x => π x = v)) A)
    (hB : Information (univ.filter (fun x => π x = v)) B) (hab : Disjoint A B)
    (he : A.card = B.card) :
    Real.exp d * affinity p q (fun φ => ‖fourier (punctured a r) φ‖)
      (fun φ => ‖fourier (punctured b s) φ‖) v ≤
      Real.exp (A.card * (Fintype.card W : ℝ) * (Real.exp 1 * (2 * ε)) ^ 2) := by
  have step := product_affinity π (fun i t => ‖fourier (a i) t‖)
      (fun i t => ‖fourier (b i) t‖)
      (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
      (fun i => spectral_disk _ (ha i)) (fun i => spectral_disk _ (hb i))
      hε hε' (fun i => spectral_small _ (ha' i)) (fun i => spectral_small _ (hb' i))
      v d hd hA hB hab he
  rw [show Fintype.card (Dual W) = Fintype.card W from AddChar.card_eq] at step
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) step
  exact sum_le_sum fun z _ => mul_le_mul (drop_slots a r hr p π hp z)
    (drop_slots b s hs q π hq (v - z)) (amplitude_nonneg ..) (amplitude_nonneg ..)

end
end PhasePrices.Transfer
