module
public import PriceTransfer.Greedy
public import PriceTransfer.Slice

@[expose] public section

/-!
# A deterministic slice estimate from its relation code

This proof uses the character group, so it needs no choice of an
additive section of a quotient. The two successive information sets
need not have the same cardinality.
-/

namespace PhasePrices.Transfer

noncomputable section
open Finset

open scoped BigOperators

variable {I : Type*} [LinearOrder I] [Fintype I]
    {W Y : Type*} [AddCommGroup W] [Fintype W] [AddCommGroup Y] [Fintype Y]

/-- A tuple of slot characters, pulled back along the observables. -/
def combine (L : I → Y →+ W) (x : I → Dual W) : Dual Y :=
  ∑ i, (x i).compAddMonoidHom (L i)

omit [Fintype W] [Fintype Y] [LinearOrder I] in
lemma combine_sub (L : I → Y →+ W) (a b : I → Dual W) :
    combine L (a - b) = combine L a - combine L b := by
  unfold combine
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => AddChar.ext _ _ fun _ => by
    simp only [Pi.sub_apply, AddChar.compAddMonoidHom_apply, AddChar.sub_apply, map_neg]

omit [Fintype Y] in
lemma product_expansion (L : I → Y →+ W) (f : I → W → ℂ) (y : Y) :
    (∏ i, f i (L i y)) = ∑ x : I → Dual W,
      (∏ i, fourier (f i) (x i)) * combine L x y := by
  simp only [combine, AddChar.sum_apply, AddChar.compAddMonoidHom_apply,
    ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i t => fourier (f i) t * t (L i y))]
  simp only [inversion]

lemma product_support (L : I → Y →+ W) (f : I → W → ℂ) (χ : Dual Y)
    (h : fourier (fun y => ∏ i, f i (L i y)) χ ≠ 0) :
    ∃ x, combine L x = χ := by
  classical
  by_contra! he
  have hz (x : I → Dual W) : fourier (fun y =>
      (∏ i, fourier (f i) (x i)) * combine L x y) χ = 0 := by
    rw [fourier_atom, ite_eq_right (he x)]
  apply h
  simp_rw [product_expansion L f]
  simp only [fourier, sum_mul, expect_sum_comm]
  exact sum_eq_zero fun x _ => hz x

lemma product_correlation (L : I → Y →+ W) (f : I → W → ℂ) (g : Y → ℂ) :
    (𝔼 y, (∏ i, f i (L i y)) * g y) =
      ∑ x : I → Dual W, (∏ i, fourier (f i) (x i)) * fourier g (-combine L x) := by
  simp_rw [product_expansion L f]
  simp only [sum_mul, expect_sum_comm, ← translated_coefficient, mul_expect]
  exact sum_congr rfl fun _ _ => expect_congr rfl fun _ _ => by ring

omit [Fintype W] [Fintype Y] in
lemma combine_split (L : I → Y →+ W) (A : Finset I) (x : I → Dual W) :
    combine L x = combine (fun i : A => L i) (fun i => x i) +
      combine (fun i : ↥(Aᶜ : Finset I) => L i) (fun i => x i) := by
  unfold combine
  rw [← sum_add_sum_compl A (fun i => (x i).compAddMonoidHom (L i))]
  exact congrArg₂ (· + ·) (A.sum_attach _).symm (Aᶜ.sum_attach _).symm

def join (A : Finset I) (a : A → Dual W) (b : ↥(Aᶜ : Finset I) → Dual W) (i : I) :=
  if h : i ∈ A then a ⟨i,h⟩ else b ⟨i,mem_compl.mpr h⟩

omit [Fintype W] in
lemma join_left (A : Finset I) (a : A → Dual W) (b : ↥(Aᶜ : Finset I) → Dual W) :
    (fun i : A => join A a b i) = a := by
  funext i
  simp [join, i.property]

omit [Fintype W] in
lemma join_right (A : Finset I) (a : A → Dual W) (b : ↥(Aᶜ : Finset I) → Dual W) :
    (fun i : ↥(Aᶜ : Finset I) => join A a b i) = b := by
  funext i
  simp [join, mem_compl.mp i.property]

omit [Fintype W] [Fintype Y] in
lemma combine_injective (L : I → Y →+ W)
    (K : Finset (I → Dual W)) (hK : ∀ x, x ∈ K ↔ combine L x = 0)
    {A : Finset I} (ha : Information K A) :
    Function.Injective (fun x => -combine (fun i : ↥(Aᶜ : Finset I) => L i) x) := by
  intro a b he
  let z : A → Dual W := fun _ => 0
  have ht : join A z a - join A z b ∈ K := by
    simp only [hK, combine_sub, combine_split L A (join A z a),
      combine_split L A (join A z b), join_left, join_right, neg_injective he, sub_self]
  have h0 : (0 : I → Dual W) ∈ K := by
    rw [hK, show (0 : I → Dual W) = 0 - 0 by rw [sub_self], combine_sub, sub_self]
  have heq := sub_eq_zero.mp (ha _ ht _ h0 fun i hi => by simp [join, hi])
  funext i
  simpa only [join, dite_eq_right (mem_compl.mp i.property), Subtype.coe_eta] using
    congrFun heq i.val

lemma pivot_projection (L : I → Y →+ W) (f : I → W → ℂ)
    (K : Finset (I → Dual W)) (hK : ∀ x, x ∈ K ↔ combine L x = 0)
    (A : Finset I) (x : ↥(Aᶜ : Finset I) → Dual W)
    (hx : fourier (fun y => ∏ i : A, f i (L i y))
      (-combine (fun i : ↥(Aᶜ : Finset I) => L i) x) ≠ 0) :
    ∃ z ∈ K, (fun i : ↥(Aᶜ : Finset I) => z i) = x := by
  let _ : DecidableEq (↥A) := LinearOrder.toDecidableEq
  obtain ⟨y,hy⟩ := product_support (fun i : A => L i) (fun i => f i) _ hx
  refine ⟨join A y x, ?_, join_right ..⟩
  rw [hK, combine_split L A, join_left, join_right, hy, neg_add_cancel]

lemma constrained_mass (f : I → W → ℂ) (hf : ∀ i w, ‖f i w‖ ≤ 1)
    (C : I → ℝ) (hc : ∀ i, 0 ≤ C i) (h : ∀ i ψ, ‖fourier (f i) ψ‖ ^ 2 ≤ C i)
    {S : Finset (I → Dual W)} {B : Finset I} (hB : Information S B) :
    ∑ x ∈ S, ‖∏ i, fourier (f i) (x i)‖ ^ 2 ≤ ∏ i ∈ Bᶜ, C i := by
  have hb : ∑ x ∈ S, (∏ i ∈ B, ‖fourier (f i) (x i)‖) ^ 2 ≤ 1 := by
    refine (hB.square_sum (fun i w => ‖fourier (f i) w‖)).trans ?_
    exact prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      fun i _ => spectral_disk _ (hf i)
  refine le_trans ?_ (mul_le_of_le_one_left (prod_nonneg fun i _ => hc i) hb)
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  rw [norm_prod, ← prod_mul_prod_compl B (fun i => ‖fourier (f i) (x i)‖),
    mul_pow, ← prod_pow _ _ (fun i => ‖fourier (f i) (x i)‖)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← prod_pow]
  exact prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ => h i _

end
end PhasePrices.Transfer
