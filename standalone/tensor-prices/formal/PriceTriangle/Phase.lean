module
public import PriceTriangle.Packing

/-!
# Symmetry of arbitrary triangle phases on the two annihilators

No degree or torsion assumption is made on the factors. The target
commutator is detected by a bilinear form. Its rank lower-bounds the
sum of the two complementary dimensions.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Triangle

open Finset Module

variable {K V G I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [CommMonoid G] [Fintype I]

/-- Local factors of the first, second and sum labels, followed by
arbitrary scalar mixed readings. -/
def factors (a b : I → Dual K V) (g : I → K → G) (u v w : V → G)
    (x y : V) : G :=
  (u x * v y * w (x+y)) * ∏ i, g i (a i x + b i y)

/-- Symmetry after division by the values on both axes, written without
division so the algebra works in any commutative monoid. -/
def Balanced (f : V → V → G) (x y : V) : Prop :=
  f x y * f y 0 * f 0 x = f y x * f x 0 * f 0 y

theorem factors_balanced (a b : I → Dual K V) (g : I → K → G)
    (u v w : V → G) {x y : V}
    (hd : ∀ i, (a i x = 0 ∧ a i y = 0) ∨ (b i x = 0 ∧ b i y = 0) ∨
       (a i x = b i x ∧ a i y = b i y) ∨ (a i x = 0 ∧ b i x = 0)) :
    Balanced (factors a b g u v w) x y := by
  have aux : (∏ i, g i (a i x + b i y)) * (∏ i, g i (a i y)) * (∏ i, g i (b i x))
            = (∏ i, g i (a i y + b i x)) * (∏ i, g i (a i x)) * (∏ i, g i (b i y)) := by
    simp only [← prod_mul_distrib]
    apply Fintype.prod_congr
    intro i
    rcases hd i with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₁,h₂,zero_add,zero_add]
      ac_rfl
    · rw [h₁,h₂,add_zero,add_zero]
      ac_rfl
    · rw [h₁,h₂,add_comm (b i x)]
      ac_rfl
    · rw [h₁,h₂,zero_add,add_zero]
      ac_rfl
  simp only [Balanced,factors,map_zero,add_zero,zero_add,add_comm y x]
  calc
    _ = (u x * v y * w (x+y) * (u y * v 0 * w y) * (u 0 * v x * w x)) *
      ((∏ i, g i (a i x + b i y)) * (∏ i, g i (a i y)) * (∏ i, g i (b i x))) := by ac_rfl
    _ = _ := by rw [aux]; ac_rfl

variable [FiniteDimensional K V]

theorem rank_le_two_dimensions (Ω : V →ₗ[K] Dual K V)
    (L H : Submodule K (Dual K V))
    (hz : ∀ x ∈ L.dualCoannihilator, ∀ y ∈ H.dualCoannihilator, Ω x y = 0) :
    finrank K Ω.range ≤ finrank K L + finrank K H := by
  let U := L.dualCoannihilator
  let F := Ω.domRestrict U
  have hr : F.range ≤ H := by
    rintro _ ⟨x,rfl⟩
    have h : Ω x ∈ H.dualCoannihilator.dualAnnihilator :=
      (Submodule.mem_dualAnnihilator _).mpr (hz x x.property)
    exact (Subspace.dualCoannihilator_dualAnnihilator_eq (W := H)) ▸ h
  have hk : F.ker.map U.subtype ≤ Ω.ker := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  have hr' := Submodule.finrank_mono hr
  have hk' := (U.equivSubtypeMap F.ker).finrank_eq.trans_le (Submodule.finrank_mono hk)
  have hu : finrank K L + finrank K U = finrank K V :=
    Subspace.finrank_add_finrank_dualCoannihilator_eq L
  have hf : finrank K F.range + finrank K F.ker = finrank K U :=
    F.finrank_range_add_finrank_ker
  have ho := Ω.finrank_range_add_finrank_ker
  omega

theorem phase_rank_bound (Ω : V →ₗ[K] Dual K V) (a b : I → Dual K V)
    (g : I → K → G) (u v w : V → G)
    (detect : ∀ x y, Balanced (factors a b g u v w) x y → Ω x y = 0)
    (L H : Submodule K (Dual K V)) (hsub : H ≤ L)
    (hs : ∀ i, a i ∈ H ∨ b i ∈ H ∨ a i - b i ∈ H ∨ (a i ∈ L ∧ b i ∈ L)) :
    finrank K Ω.range ≤ finrank K L + finrank K H := by
  apply rank_le_two_dimensions
  intro x hx y hy
  have hd := (Submodule.mem_dualCoannihilator x).mp hx
  have he := (Submodule.mem_dualCoannihilator y).mp hy
  apply detect
  apply factors_balanced
  intro i
  rcases hs i with h | h | h | h
  · exact Or.inl ⟨hd _ (hsub h),he _ h⟩
  · exact Or.inr (Or.inl ⟨hd _ (hsub h),he _ h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨sub_eq_zero.mp (hd _ (hsub h)),sub_eq_zero.mp (he _ h)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hd _ h.1,hd _ h.2⟩))

/-- Sharp discrete three-flag inequality for the rank of a detected form. -/
theorem three_flags (Ω : V →ₗ[K] Dual K V) (a b : I → Dual K V)
    (g : I → K → G) (u v w : V → G)
    (detect : ∀ x y, Balanced (factors a b g u v w) x y → Ω x y = 0)
    (A B C : Flag K (Dual K V)) (N : ℕ)
    (cover : ∀ i, ∃ j k l : ℕ, N ≤ j+k+l ∧
      a i ∈ A j ∧ b i ∈ B k ∧ a i - b i ∈ C l) :
    N * finrank K Ω.range ≤ 2 * (A.cost N + B.cost N + C.cost N) := by
  apply le_trans _ (Nat.mul_le_mul_left 2 (A.pack_cost B C N))
  apply Flag.paired_cost
  intro l h hl hh he
  apply phase_rank_bound Ω a b g u v w detect _ _ ((A.pack B C N).anti hl)
  intro i
  obtain ⟨j,k,r,hN,ha,hb,hc⟩ := cover i
  exact A.pack_split B C (show a i = b i + (a i - b i) by abel)
    ha hb hc hN hl hh he

end PhasePrices.Triangle
