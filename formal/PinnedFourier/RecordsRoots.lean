import PinnedFourier.RecordsChain

/-! At the starting level the row and the column range over the same
four ancestors. Each coordinate can then use a bounded number of
geometric descendants. -/

open Finset
noncomputable section
namespace PinnedFourier.Records

structure Start (α : Type*) where
  roots : Finset α
  weight : α → ℝ
  sub : α → Finset α
  slot : Fin 7 → Fin 4

namespace Start
variable {α : Type*} (F : Start α)

def choices : Finset (Fin 4 → α) := Fintype.piFinset fun _ => F.roots

def above (p : Fin 4 → α) : Finset (Octet α) :=
  F.sub (p 0) ×ˢ Fintype.piFinset (fun i => F.sub (p (F.slot i)))

structure Covers (S : Finset (Octet α)) (p C : ℝ) : Prop where
  law : Family F.roots F.weight 1 p
  count : ∀ x ∈ F.roots, ((F.sub x).card : ℝ) ≤ C
  shared : ∀ z ∈ S, ∃ q ∈ F.choices, z.1 ∈ F.sub (q 0) ∧
    ∀ i, z.2 i ∈ F.sub (q (F.slot i))

theorem above_card {S : Finset (Octet α)} {p C : ℝ} (h : F.Covers S p C)
    {q : Fin 4 → α} (hq : q ∈ F.choices) :
    ((F.above q).card : ℝ) ≤ C^8 := by
  have hmem : ∀ i, q i ∈ F.roots := Fintype.mem_piFinset.mp hq
  have hfirst := h.count (q 0) (hmem 0)
  have hrest := pi_size (s := fun i => F.sub (q (F.slot i)))
    (fun i => h.count _ (hmem _))
  rw [above,card_product,Nat.cast_mul,show 8 = 7+1 by rfl,pow_succ']
  exact mul_le_mul hfirst hrest (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hfirst)

theorem start_size {S : Finset (Octet α)} {p C : ℝ} (h : F.Covers S p C)
    (hp : 0 < p) : (S.card : ℝ) ≤ (2 / p)^4 * C^8 := by
  classical
  have hr : (F.roots.card : ℝ) ≤ 2 / p := by simpa using h.law.card_bound hp
  have hq : (F.choices.card : ℝ) ≤ (2 / p)^4 :=
    pi_size (s := fun _ : Fin 4 => F.roots) fun _ => hr
  have hs : S ⊆ F.choices.biUnion F.above := by
    intro z hz
    obtain ⟨q,hq,h₀,h₁⟩ := h.shared z hz
    exact mem_biUnion.mpr ⟨q,hq,mem_product.mpr ⟨h₀,Fintype.mem_piFinset.mpr h₁⟩⟩
  calc
    _ ≤ ∑ q ∈ F.choices, ((F.above q).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast (card_le_card hs).trans card_biUnion_le
    _ ≤ ∑ _q ∈ F.choices, C^8 := sum_le_sum fun q hq => F.above_card h hq
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hq (by positivity)

theorem start_potential {S : Finset (Octet α)} {p C P : ℝ} (h : F.Covers S p C)
    (hp : 0 < p) (hP : 0 ≤ P) (hle : P ≤ p) :
    (S.card : ℝ)^4 * P^31 ≤ 2^16 * C^32 * p^15 := by
  apply (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (F.start_size h hp) 4)
    (pow_le_pow_left₀ hP hle 31) (pow_nonneg hP 31) (by positivity)).trans
  apply le_of_eq
  rw [mul_pow,div_pow,div_pow]
  field_simp

end Start
end PinnedFourier.Records
