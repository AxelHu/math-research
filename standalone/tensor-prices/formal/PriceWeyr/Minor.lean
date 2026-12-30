module

public import PriceWeyr.Realization
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Specializing polynomial matrices at high-degree labels

The bound is by the sum of the column degrees, even for rectangular
matrices. A maximal minor is chosen after specialization, so the proof
does not assume that any particular minor survives.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Weyr.Probe

open Matrix Polynomial Binary

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem basis_rows {K : Type*} [Field K] (A : Matrix I J K) :
    ∃ f : Fin A.rank → I, Function.Injective f ∧
      LinearIndependent K (A.row ∘ f) := by
  classical
  obtain ⟨κ,r,hr,hs,hi⟩ := exists_linearIndependent' K A.row
  let _ := Fintype.ofInjective r hr
  have hcard := linearIndependent_iff_card_eq_finrank_span.mp hi
  rw [Set.finrank, hs, Matrix.finrank_span_range_row] at hcard
  let e : Fin A.rank ≃ κ := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hcard])
  exact ⟨r ∘ e, hr.comp e.injective, hi.comp e e.injective⟩

theorem rank_minor {K : Type*} [Field K] (A : Matrix I J K) :
    ∃ (f : Fin A.rank → I) (g : Fin A.rank → J),
      Function.Injective g ∧ (A.submatrix f g).det ≠ 0 := by
  obtain ⟨f,_,hi⟩ := basis_rows A
  let B := (A.submatrix f id)ᵀ
  have hb : B.rank = A.rank := by
    unfold B
    rw [rank_transpose]
    exact (LinearIndependent.rank_matrix (M := A.submatrix f id) hi).trans (Fintype.card_fin _)
  obtain ⟨g,hg,hj⟩ := basis_rows B
  let e : Fin A.rank ≃ Fin B.rank := finCongr hb.symm
  refine ⟨f,g ∘ e,hg.comp e.injective,?_⟩
  have hl : LinearIndependent K (A.submatrix f (g ∘ e)).col := hj.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp hl)).ne_zero

omit [Fintype I] in
theorem minor_degree (A : Matrix I J Bit[X]) (d : J → ℕ)
    (hd : ∀ i j, (A i j).natDegree ≤ d j) {k : ℕ} (f : Fin k → I)
    (g : Fin k → J) (hg : Function.Injective g) :
    (A.submatrix f g).det.natDegree ≤ ∑ j, d j := by
  classical
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  apply Finset.sum_le_sum_of_injOn g hg.injOn (Finset.subset_univ _)
  · exact fun i _ => hd _ _
  · exact fun _ _ _ => Nat.zero_le _

private theorem rank_transfer (A : Matrix I J Bit[X]) (d : J → ℕ)
    (hd : ∀ i j, (A i j).natDegree ≤ d j) (p q : Label) (hq : ∑ j, d j < deg q) :
    (A.map (AdjoinRoot.mk p.val)).rank ≤ (A.map (AdjoinRoot.mk q.val)).rank := by
  let _ : Fact (Irreducible p.val) := ⟨p.property.2.1⟩
  let _ : Fact (Irreducible q.val) := ⟨q.property.2.1⟩
  obtain ⟨f,g,hg,hdet⟩ := rank_minor (A.map (AdjoinRoot.mk p.val))
  have hne : (A.submatrix f g).det ≠ 0 := by
    intro he
    apply hdet
    exact ((AdjoinRoot.mk p.val).map_det (A.submatrix f g)).symm.trans (by rw [he,map_zero])
  have hq' : ((A.map (AdjoinRoot.mk q.val)).submatrix f g).det ≠ 0 := by
    intro he
    have hdiv := AdjoinRoot.mk_eq_zero.mp
      (((AdjoinRoot.mk q.val).map_det (A.submatrix f g)).trans he)
    exact hq.not_ge ((natDegree_le_of_dvd hdiv hne).trans (minor_degree A d hd f g hg))
  have hr := (A.map (AdjoinRoot.mk q.val)).rank_submatrix_le f g
  rw [rank_of_det_ne_zero hq', Fintype.card_fin] at hr
  exact hr

theorem rank_same (A : Matrix I J Bit[X]) (d : J → ℕ)
    (hd : ∀ i j, (A i j).natDegree ≤ d j) (p q : Label)
    (hp : ∑ j, d j < deg p) (hq : ∑ j, d j < deg q) :
    (A.map (AdjoinRoot.mk p.val)).rank = (A.map (AdjoinRoot.mk q.val)).rank :=
  (rank_transfer A d hd p q hq).antisymm (rank_transfer A d hd q p hp)

omit [Fintype I] in
theorem kernel_card {L : Type*} [Field L] (A : Matrix I J L) :
    Nat.card {v // A *ᵥ v = 0} = Nat.card L ^ (Fintype.card J - A.rank) := by
  change Nat.card (LinearMap.ker A.mulVecLin) = _
  rw [Module.natCard_eq_pow_finrank (K := L)]
  have hr := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi] at hr
  rw [← hr, Nat.add_sub_cancel_left]

omit [Fintype I] in
theorem specialized_card (A : Matrix I J Bit[X]) (p : Label) :
    Nat.card {v // A.map (AdjoinRoot.mk p.val) *ᵥ v = 0} =
      (2 ^ deg p) ^ (Fintype.card J - (A.map (AdjoinRoot.mk p.val)).rank) := by
  let _ : Fact (Irreducible p.val) := ⟨p.property.2.1⟩
  let _ : Module.Finite Bit (AdjoinRoot p.val) := p.property.1.finite_adjoinRoot
  rw [kernel_card,Module.natCard_eq_pow_finrank (K := Bit),Nat.card_zmod,
    cyclic_size p.property.1.ne_zero]
  rfl

end PhasePrices.Weyr.Probe
