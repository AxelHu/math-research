import EntropySubgroups.Information.Basic

/-!
# Separating a law from finite subgroups by entropy alone

A signal is determined by its coset and a residual point of the subgroup.
This gives a uniform bound over all finite subgroups of the ambient group.
-/

noncomputable section

open Finset Real EntropyIncrements.Gauss

namespace EntropySubgroups.Profile

variable {Ω G : Type*} [Fintype Ω] [AddCommGroup G]

private theorem entropy_card {A : Type*} [Finite A] [Nonempty A]
    (w : Ω → ℝ) (Y : Ω → A) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) :
    discreteEntropy w Y ≤ log (Nat.card A) := by
  classical
  letI := Fintype.ofFinite A
  let n := (Nat.card A : ℝ)
  let v := fun _ : A => n⁻¹
  have hn : 0 < n := Nat.cast_pos.mpr Nat.card_pos
  have ht : ∑ i, v i = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    exact mul_inv_cancel₀ hn.ne'
  have hp (a : A) : Information.pointMass v id a = n⁻¹ := by
    simp [Information.pointMass, v]
  have h := discreteEntropy_le_cross w Y v id hw hs (fun _ => (inv_pos.mpr hn).le)
    ht (fun i => (hp _).symm ▸ inv_pos.mpr hn)
  simpa only [hp, log_inv, neg_neg, ← sum_mul, hs, one_mul] using h

theorem entropy_le_quotient_add (w : Ω → ℝ) (Y : Ω → G)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (V : AddSubgroup G) [Finite V] :
    discreteEntropy w Y ≤
      discreteEntropy w (fun i => QuotientAddGroup.mk' V (Y i)) + log (Nat.card V) := by
  choose rep hrep using QuotientAddGroup.mk'_surjective V
  let q := fun i => QuotientAddGroup.mk' V (Y i)
  let z := fun i => (⟨Y i - rep (q i),
    QuotientAddGroup.eq_iff_sub_mem.mp (hrep (q i)).symm⟩ : V)
  have h : discreteEntropy w Y ≤ discreteEntropy w (fun i => (q i, z i)) := by
    apply discreteEntropy_le_of_fibres w _ _ hw
    intro i j he
    obtain ⟨hq,hz⟩ := Prod.mk.inj he
    have ht : Y i - rep (q i) = Y j - rep (q j) := congrArg Subtype.val hz
    rw [hq] at ht
    exact sub_left_inj.mp ht
  exact h.trans ((discreteEntropy_joint_le w q z hw hs).trans
    (add_le_add le_rfl (entropy_card w z hw hs)))

theorem half_distance_le_gap (w : Ω → ℝ) (Y : Ω → G)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (V : AddSubgroup G) [Finite V] :
    |discreteEntropy w Y - log (Nat.card V)| / 2 ≤ subgroupGap w Y V := by
  have ht := entropy_le_quotient_add w Y hw hs V
  have hn := discreteEntropy_nonneg w (fun i => QuotientAddGroup.mk' V (Y i)) hw hs
  rw [subgroupGap, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), abs_le]
  constructor <;> linarith only [ht, hn]

/-- If the entropy of the sum is within one nat above the target, the
same separation works for every subgroup, even for small or negative R. -/
theorem separated_of_order_gap (w : Ω → ℝ) (Y : Ω → G)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) {t R : ℝ}
    (hl : t ≤ discreteEntropy w Y) (hu : discreteEntropy w Y ≤ t+1)
    (hR : ∀ V : AddSubgroup G, R ≤ |t - log (Nat.card V)|) :
    Separated w Y (max 0 ((R-1)/2)) := by
  intro V hV
  have hg := half_distance_le_gap w Y hw hs V
  have hb : |t - discreteEntropy w Y| ≤ 1 := abs_le.mpr
    ⟨by linarith only [hu], by linarith only [hl]⟩
  have hd := abs_sub_le t (discreteEntropy w Y) (log (Nat.card V))
  apply le_trans _ hg
  exact max_le (by positivity) (by linarith only [hR V, hb, hd])

end EntropySubgroups.Profile
