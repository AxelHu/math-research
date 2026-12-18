import ConditionalPowers.CopyHoeffding
import ConditionalPowers.NormalizedCopies
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The scalar Hoeffding bound for the actual normalized copies,
applied in a fixed orthonormal basis and combined by a finite union
estimate. The bound is independent of the number of copied histories. -/
noncomputable section
namespace ConditionalPowers.VectorCopyTail
open Finset Real CopyHoeffding NormalizedCopies
open scoped RealInnerProductSpace
variable {V I J K : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [DecidableEq J] [Fintype K] [Nonempty K]

theorem coord_detect (b : OrthonormalBasis K ℝ V) (x : V) {t : ℝ}
    (ht : 0≤t) (hx : t≤‖x‖) :
    ∃ k, t/Real.sqrt (Fintype.card K:ℝ)≤|⟪b k,x⟫| := by
  classical
  let d := (Fintype.card K:ℝ)
  have hd : 0<d := by
    change 0<(Fintype.card K:ℝ)
    exact_mod_cast (Fintype.card_pos : 0<Fintype.card K)
  let α := t/Real.sqrt d
  by_contra! h
  have hα : 0<α := (abs_nonneg _).trans_lt (h (Classical.choice inferInstance))
  have ht' : ‖x‖^2 < t^2 := by
    calc
      _ = ∑ k, ⟪b k,x⟫^2 := (b.sum_sq_inner_right x).symm
      _ < ∑ _k : K, α^2 := by
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro j _
        rw [← sq_abs (⟪b j,x⟫)]
        exact pow_lt_pow_left₀ (h j) (abs_nonneg _) (by norm_num)
      _ = d*α^2 := by simp [d,nsmul_eq_mul]
      _ = _ := by
        rw [show α^2=t^2/d by dsimp only [α]; rw [div_pow,Real.sq_sqrt hd.le]]
        field_simp
  exact (not_lt_of_ge (pow_le_pow_left₀ ht hx 2)) ht'

theorem copy_euclidean_tail
    (p : J→I→ℝ) (Z : J→I→V) (hp : ∀ j i,0≤p j i) (hp1 : ∀ j,∑ i,p j i=1)
    (b : OrthonormalBasis K ℝ V) (hJ : 0<(Fintype.card J:ℝ))
    (hm : ∀ k j,∑ i,p j i*⟪b k,Z j i⟫=0)
    {D t : ℝ} (hD : 0<D) (hZ : ∀ j i,‖Z j i‖≤D) (ht : 0≤t) :
    (∑ w : J→I with t≤‖normalizedPosition Z w‖,∏ j,p j (w j)) ≤
      (2*(Fintype.card K:ℝ))*exp (-t^2/(2*D^2*(Fintype.card K:ℝ))) := by
  classical
  let q (w : J→I) := ∏ j,p j (w j)
  have hq (w : J→I) : 0≤q w := Finset.prod_nonneg fun j _=>hp j (w j)
  let d := (Fintype.card K:ℝ)
  have hd : 0<d := by
    change 0<(Fintype.card K:ℝ)
    exact_mod_cast (Fintype.card_pos : 0<Fintype.card K)
  let α := t/Real.sqrt d
  have hα : 0≤α := by dsimp only [α]; positivity
  let Y (k : K) (w : J→I) := ⟪b k,normalizedPosition Z w⟫
  have hY (k : K) (w : J→I) :
      Y k w=(sqrt (Fintype.card J:ℝ))⁻¹*(∑ j,⟪b k,Z j (w j)⟫) := by
    simp only [Y,normalizedPosition,real_inner_smul_right,inner_sum]
  have hD' (k : K) (j : J) (i : I) : |⟪b k,Z j i⟫|≤D := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [b.orthonormal.norm_eq_one,one_mul]
    exact hZ j i
  have hPos (k : K) : (∑ w with α≤Y k w,q w)≤exp (-α^2/(2*D^2)) := by
    simpa only [hY,q] using normalized_hoeffding p (fun j i=>⟪b k,Z j i⟫)
      hp hp1 (hm k) hD (hD' k) hα hJ
  have hNeg (k : K) : (∑ w with α≤ -Y k w,q w)≤exp (-α^2/(2*D^2)) := by
    have hm' (j : J) : (∑ i,p j i*(-⟪b k,Z j i⟫))=0 := by
      simp_rw [mul_neg,Finset.sum_neg_distrib,hm k,neg_zero]
    have hD'' (j : J) (i : I) : |-⟪b k,Z j i⟫|≤D := by simpa only [abs_neg] using hD' k j i
    simpa only [hY,Finset.sum_neg_distrib,mul_neg,q] using
      normalized_hoeffding p (fun j i=> -⟪b k,Z j i⟫) hp hp1 hm' hD hD'' hα hJ
  have hDet (w : J→I) :
      (if t≤‖normalizedPosition Z w‖ then q w else 0)≤
        ∑ k,((if α≤Y k w then q w else 0)+(if α≤ -Y k w then q w else 0)) := by
    have h₁ (k : K) : 0≤(if α≤Y k w then q w else 0) := by split <;> simp [hq]
    have h₂ (k : K) : 0≤(if α≤ -Y k w then q w else 0) := by split <;> simp [hq]
    by_cases hw : t≤‖normalizedPosition Z w‖
    · obtain ⟨k,hk⟩ := coord_detect b _ ht hw
      rw [if_pos hw]
      have hk' : α≤Y k w ∨ α≤ -Y k w := by
        change α≤|Y k w| at hk
        rw [abs_eq_max_neg,le_max_iff] at hk
        exact hk
      refine le_trans ?_ (Finset.single_le_sum (fun j _=>add_nonneg (h₁ j) (h₂ j))
        (Finset.mem_univ k))
      rcases hk' with h|h
      · rw [if_pos h]; exact le_add_of_nonneg_right (h₂ k)
      · rw [if_pos h]; exact le_add_of_nonneg_left (h₁ k)
    · rw [if_neg hw]
      exact Finset.sum_nonneg fun j _=>add_nonneg (h₁ j) (h₂ j)
  calc
    _ = ∑ w,if t≤‖normalizedPosition Z w‖ then q w else 0 := Finset.sum_filter _ _
    _ ≤ ∑ w,∑ k,((if α≤Y k w then q w else 0)+(if α≤ -Y k w then q w else 0)) :=
      Finset.sum_le_sum fun w _=>hDet w
    _ = ∑ k,((∑ w with α≤Y k w,q w)+(∑ w with α≤ -Y k w,q w)) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter,Finset.sum_add_distrib]
    _ ≤ ∑ _k : K, (exp (-α^2/(2*D^2))+exp (-α^2/(2*D^2))) :=
      Finset.sum_le_sum fun k _=>add_le_add (hPos k) (hNeg k)
    _ = _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul]
      have hScale : -α^2/(2*D^2)= -t^2/(2*D^2*d) := by
        unfold α
        rw [div_pow,Real.sq_sqrt hd.le]
        field_simp
      rw [hScale]
      unfold d
      ring

end ConditionalPowers.VectorCopyTail
