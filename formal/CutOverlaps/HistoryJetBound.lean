import CutOverlaps.HistoryJetChain

/-! Finite order bounds concern positive order derivatives. They
are invariant under translation of the output coordinate. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Jet

variable {n : ℕ} {g f : ℝ → ℝ} {x M V v : ℝ}

def Bound (f : ℝ → ℝ) (x : ℝ) (n : ℕ) (M : ℝ) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ n → |iteratedDeriv i f x| ≤ M

theorem Bound.mono (h : Bound f x n M) {k : ℕ} (le : k ≤ n) (big : M ≤ V) :
    Bound f x k V := fun i hi h' => (h i hi (h'.trans le)).trans big

theorem Bound.next (h : Bound f x n M) (a : |iteratedDeriv (n+1) f x| ≤ M) :
    Bound f x (n+1) M := by
  intro i hi le
  rcases le.eq_or_lt with rfl|lt
  · exact a
  exact h i hi (Nat.le_of_lt_succ lt)

theorem analytic (h : AnalyticAt ℝ f x) (n : ℕ) : AnalyticAt ℝ (iteratedDeriv n f) x := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero]
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem compact {I : Set ℝ} (hi : IsCompact I)
    (hf : AnalyticOnNhd ℝ f I) (n : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ I, Bound f x n B := by
  induction n with
  | zero => exact ⟨1,le_rfl,fun _ _ _ a b => by omega⟩
  | succ n ih =>
    obtain ⟨M,hM,m⟩ := ih
    obtain ⟨V,a⟩ := hi.exists_bound_of_continuousOn
      (show ContinuousOn (iteratedDeriv (n+1) f) I from
        fun y hy => (analytic (hf y hy) _).continuousAt.continuousWithinAt)
    refine ⟨max M V,hM.trans (le_max_left _ _),?_⟩
    intro x hx
    refine ((m x hx).mono le_rfl (le_max_left _ _)).next ?_
    rw [←Real.norm_eq_abs]
    exact (a x hx).trans (le_max_right _ _)

theorem finite {A : Type*} [Finite A] {I : Set ℝ} (hi : IsCompact I)
    {u : A → ℝ → ℝ} (hf : ∀ i, AnalyticOnNhd ℝ (u i) I) (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i x, x ∈ I → Bound (u i) x n B := by
  choose B _ hb using fun i => compact hi (hf i) n
  obtain ⟨V,h⟩ := (Set.finite_range B).bddAbove
  exact ⟨max 1 V,le_max_left _ _,fun i x hx =>
    (hb i x hx).mono le_rfl ((h (mem_range_self _)).trans (le_max_right _ _))⟩

theorem compose {M : ℝ} (hM : 1 ≤ M) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f g : ℝ → ℝ) (x V : ℝ), 0 ≤ V →
      AnalyticAt ℝ g (f x) → AnalyticAt ℝ f x →
      Bound g (f x) n V → Bound f x n M → Bound (g ∘ f) x n (C*V) := by
  let c (j : Fin (n+1)) := factor j M
  obtain ⟨C,h⟩ := (Set.finite_range c).bddAbove
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro f g x V hV hg hf G F j hj le
  rw [iteratedDeriv_comp_eq_sum_orderedFinpartition
    (hg.contDiffAt (n := j)) hf.contDiffAt le_rfl]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have part (p : OrderedFinpartition j) :
      |iteratedDeriv p.length g (f x) * ∏ i, iteratedDeriv (p.partSize i) f x| ≤ V * M^j := by
    rw [abs_mul,Finset.abs_prod]
    refine mul_le_mul (G _ (p.length_pos hj) (p.length_le.trans le)) ?_
      (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) hV
    refine (Finset.prod_le_prod (fun _ _ => abs_nonneg _)
      (fun i _ => F _ (p.partSize_pos i) ((p.partSize_le i).trans le))).trans ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact pow_le_pow_right₀ hM p.length_le
  refine (Finset.sum_le_sum (fun p _ => part p)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm V,←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((h (mem_range_self (⟨j,Nat.lt_succ_of_le le⟩ : Fin (n+1)))).trans (le_max_right _ _)) hV

end CutOverlaps.History.Jet
