module

public import PriceTrunc.Bend

/-!
# From single-site errors to a retained overlap

On the joint register, the lift of a local contraction is a contraction.
The telescoping estimate only tests the loss of each original target.
Its argument is independent of how the registers are grouped for each
site and does not require commutativity of the lifted contractions.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Truncation

open Real Finset
open scoped InnerProductSpace

section Lift

variable {κ σ : Type*} [Fintype κ] [Fintype σ]

def lift (σ : Type*) [Fintype σ] (A : Register κ →L[ℂ] Register κ) :
    Register (κ × σ) →L[ℂ] Register (κ × σ) :=
  LinearMap.toContinuousLinearMap
    { toFun := localApply A
      map_add' := by
        intro U V
        have he (j : σ) : column (U + V) j = column U j + column V j := rfl
        apply PiLp.ext
        intro ij
        change (A (column (U + V) ij.2)).ofLp ij.1 = _
        rw [he,map_add]
        rfl
      map_smul' := by
        intro c V
        have he (j : σ) : column (c • V) j = c • column V j := rfl
        apply PiLp.ext
        intro ij
        change (A (column (c • V) ij.2)).ofLp ij.1 = _
        rw [he,map_smul]
        rfl }

theorem lift_complement (A : Register κ →L[ℂ] Register κ) (V : Register (κ × σ)) :
    V - lift σ A V = localApply (1 - A) V := rfl

theorem lift_contraction (σ : Type*) [Fintype σ] {A : Register κ →L[ℂ] Register κ}
    (ha : ‖A‖ ≤ 1) : ‖lift σ A‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun V => ?_
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖localApply A V‖^2 ≤ ‖V‖^2
  rw [localApply_sq,← sum_columns_sq V]
  refine sum_le_sum fun j _ => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ?_
  exact (A.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)

end Lift

section Sequence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Apply the contractions successively, starting with the tail. -/
def run (L : List (E →L[ℂ] E)) (v : E) : E := L.foldr (fun P w => P w) v

theorem telescope (L : List (E →L[ℂ] E)) (V : E) (ε : ℝ)
    (hL : ∀ P ∈ L, ‖P‖ ≤ 1 ∧ ‖V - P V‖ ≤ ε) :
    ‖V - run L V‖ ≤ L.length * ε := by
  induction L with
  | nil =>
    change ‖V - V‖ ≤ ((0 : ℕ) : ℝ) * ε
    simp
  | cons P L ih =>
    obtain ⟨hp,he⟩ := hL P List.mem_cons_self
    have ht := ih (fun A hA => hL A (List.mem_cons_of_mem _ hA))
    have hw : ‖P (V - run L V)‖ ≤ ‖V - run L V‖ :=
      (P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hp)
    have heq : V - run (P :: L) V = V - P V + P (V - run L V) := by
      rw [map_sub,sub_add_sub_cancel]
      rfl
    rw [heq,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      add_comm ((L.length : ℝ) * ε) ε]
    exact (norm_add_le _ _).trans (add_le_add he (hw.trans ht))

/-- The product of m contractions, each losing at most exp(-t)/(2m)
on the target, retains at least half of an overlap of size exp(-t). -/
theorem half_overlap (L : List (E →L[ℂ] E)) (V Y : E) {t : ℝ}
    (hm : 0 < L.length) (hy : ‖Y‖ ≤ 1) (ho : exp (-t) ≤ ‖⟪V,Y⟫_ℂ‖)
    (hL : ∀ P ∈ L, ‖P‖ ≤ 1 ∧ ‖V - P V‖ ≤ exp (-t) / (2 * L.length)) :
    exp (-t) / 2 ≤ ‖⟪run L V,Y⟫_ℂ‖ := by
  have hp : (0 : ℝ) < L.length := Nat.cast_pos.mpr hm
  have ht := telescope L V _ hL
  rw [div_mul_eq_div_div_swap,← mul_div_assoc,mul_div_cancel₀ _ hp.ne'] at ht
  have he := norm_sub_norm_le ⟪V,Y⟫_ℂ ⟪run L V,Y⟫_ℂ
  rw [← inner_sub_left] at he
  have hle := he.trans ((norm_inner_le_norm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hy))
  linarith only [ho,ht,hle]

end Sequence
end PhasePrices.Truncation
