import PairedEntropy.Grid

/-! Drop a common almost-normal axis, then use the full Gram-Schmidt recursion on its orthogonal complement. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

open scoped RealInnerProductSpace
open Module

namespace PairedEntropy


variable {E I K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {U : Submodule ℝ E} {S : Finset I} {T : Finset K} {x : I → E} {y : K → E}
  {M P B : ℝ}

theorem normal_diameter {e : E} {N : ℝ} (hb : 0 ≤ B)
    (hx : ∀ i ∈ S, B*|⟪e,x i⟫| ≤ N) :
    ∀ i ∈ S, ∀ j ∈ S, B*|⟪e,x i⟫-⟪e,x j⟫| ≤ 2*N := by
  intro i hi j hj
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) hb).trans
  rw [mul_add,_root_.two_mul]
  exact add_le_add (hx i hi) (hx j hj)

def boxCost (n : ℕ) (M P N : ℝ) :=
  gramCost n M (P+N*M) * (((2*(2+((n:ℝ)+2*N)))^(n+1))^2)

theorem box_one (n : ℕ) {N : ℝ} (hm : 0 ≤ M) (hp : 0 ≤ P) (hn : 0 ≤ N) :
    1 ≤ boxCost n M P N := by
  have he : 1 ≤ 2*(2+((n:ℝ)+2*N)) := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact one_le_mul_of_one_le_of_one_le (gram_one n hm (by positivity))
    (one_le_pow₀ (one_le_pow₀ he))

theorem tangent_count [FiniteDimensional ℝ E] {n : ℕ} {N : ℝ}
    (hd : finrank ℝ E = n+1) (hs : S.Nonempty) (ht : T.Nonempty)
    (hm : 0 ≤ M) (hp : 0 ≤ P) (hn : 0 ≤ N) (hb : 1 ≤ B)
    (D : Pairing ⊤ S T x y M P B) (GX : Grid S x B (n+1)) (GY : Grid T y B (n+1))
    (e : E) (he : ‖e‖ = 1) (hx : ∀ i ∈ S, B*|⟪e,x i⟫| ≤ N)
    (hy : ∀ j ∈ T, B*|⟪e,y j⟫| ≤ N) :
    (S.card:ℝ)*T.card ≤ boxCost n M P N * B^n := by
  have hb' := zero_le_one.trans hb
  have hdim := cut_dim ((finrank_top ℝ E).trans hd) Submodule.mem_top he
  have hxy (i) (hi : i ∈ S) (j) (hj : j ∈ T) :
      B* |⟪e,x i⟫| * |⟪e,y j⟫| ≤ N*M :=
    mul_le_mul (hx i hi) ((unit_bound he _).trans (D.right _ hj).2) (abs_nonneg _) hn
  have hQ := add_nonneg hp (mul_nonneg hn hm)
  have hcut := residual_pair he hb' D (Subset.rfl) (Subset.rfl) Submodule.mem_top
    hxy
  obtain ⟨A,C,hA,hC,hA',hC',hX,hY,hZ⟩ := gram n hdim hs ht hm hQ hb hcut
  have h₁ := tight_lift he hb' hA (normal_diameter hb' hx) hX
  have h₂ := tight_lift he hb' hC (normal_diameter hb' hy) hY
  have h₃ : 0 ≤ (n:ℝ)+2*N := by positivity
  have h₄ := mul_le_mul (grid_count GX hA hA' h₃ h₁) (grid_count GY hC hC' h₃ h₂)
    (Nat.cast_nonneg _) (by positivity)
  have h₅ := zero_le_one.trans (gram_one n hm hQ)
  apply hZ.trans
  apply (mul_le_mul_of_nonneg_left h₄ (by positivity)).trans_eq
  rw [boxCost,sq,mul_right_comm]

end PairedEntropy
