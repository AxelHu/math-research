import CircleLists.Ordered.BlockEnergy

/-! Symmetry, contraction and positivity for the amplitudes of the paper. Complex masks still obey the norm bounds. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

variable {Z W C : Type*}

def positiveMasks (L : List (Mask Z W C)) :=
  ∀ P ∈ L, ∀ z w, (0:ℂ) ≤ P.atPin z w

theorem full_norm (L : List (Mask Z W C)) (z : Z) (w : W) :
    ‖full L z w‖ ≤ 1 := by
  induction L with
  | nil => simp [full]
  | cons P L ih =>
    change ‖P.atPin z w * full L z w‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ (P.contract _ _) (norm_nonneg _) ih

theorem full_nonneg {L : List (Mask Z W C)} (h : positiveMasks L) (z : Z) (w : W) :
    (0:ℂ) ≤ full L z w := by
  induction L with
  | nil => simp [full]
  | cons P L ih =>
    change (0:ℂ) ≤ P.atPin z w * full L z w
    exact mul_nonneg (h P List.mem_cons_self z w)
      (ih (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)))

theorem surviving_norm (L : List (Mask Z W C)) (z y : Z) (w : W) :
    ‖surviving L z y w‖ ≤ 1 := by
  rw [surviving,norm_mul,RCLike.norm_conj]
  exact mul_le_one₀ (full_norm _ _ _) (norm_nonneg _) (full_norm _ _ _)

theorem surviving_positive {L : List (Mask Z W C)} (h : positiveMasks L)
    (z y : Z) (w : W) :
    0 ≤ surviving L z y w ∧ surviving L z y w = surviving L y z w := by
  have he : separate L z y = separate L y z := by
    unfold separate
    congr 1
    funext P
    simp [ne_comm]
  have ht : positiveMasks (separate L y z) :=
    fun P hP => h P (List.mem_filter.mp hP).1
  have hh (v : Z) : conj (full (separate L y z) v w) = full (separate L y z) v w :=
    Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp (full_nonneg ht v w)).2.symm
  rw [surviving,surviving,he,hh,hh]
  exact ⟨mul_nonneg (full_nonneg ht _ _) (full_nonneg ht _ _),mul_comm _ _⟩

namespace Weights

variable {I : Type*} [Fintype I] (P : Weights I)

theorem pair_positive {L : I → List (Mask Z W C)} (h : ∀ i, positiveMasks (L i))
    (z y : Z) (w : W) :
    0 ≤ P.pairFactor L z y w ∧ P.pairFactor L z y w = P.pairFactor L y z w := by
  constructor
  · apply sum_nonneg
    intro i _
    rw [Complex.real_smul]
    exact mul_nonneg (Complex.zero_le_real.mpr (P.nn i)) (surviving_positive (h i) z y w).1
  · apply sum_congr rfl
    intro i _
    rw [(surviving_positive (h i) z y w).2]

end Weights

end CircleLists.Ordered
