import MultiplicativeConvolutions.DisplacementProgression
import MultiplicativeConvolutions.FiniteGridObservationEntropy

/-! On a near-displacement path the coarse and transverse grids take
boundedly many combined values; the fine grid has bounded multiplicity. -/
noncomputable section
namespace MultiplicativeConvolutions.DisplacementLabelCounting
open Set
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.CalendarGridList
open MultiplicativeConvolutions.DisplacementProgression
open scoped Classical

variable {J : Type*} [Fintype J]
def clipWord (r : ℕ) (u : J→ℤ) : GridWord J r := fun j=>clipCoordinate r (u j)

theorem clipped_nearby_labels (r M : ℕ) (c x : J→ℝ) (h : ∀ j,|x j-c j|≤(M:ℝ)) :
    floorWord r x∈(candidates (M+1) (gridIndex 1 c)).image (clipWord r) := by
  apply Finset.mem_image.mpr
  refine ⟨gridIndex 1 x,gridIndex_mem_candidates 1 x c M (by simpa only [one_mul] using h),?_⟩
  unfold clipWord floorWord gridIndex
  simp only [one_mul]

theorem near_path_coarse_transverse_card
    (N M K r s : ℕ) (x : ℕ→J→ℝ) (z : J→ℝ) (P : (J→ℝ)→(J→ℝ)) (hN : 0<N)
    (hStep : ∀ i<N,∀ j,|x (i+1) j-x i j-z j|≤(N:ℝ)⁻¹)
    (hZ : ∀ j,|z j|≤(M:ℝ))
    (hP : ∀ y c : J→ℝ,∀ a : ℝ,(∀ j,|y j-(c j+a*z j)|≤1)→
      ∀ j,|P y j-P c j|≤(K:ℝ)) :
    (Finset.univ.image (fun i : Fin N=>
      (floorWord r (fun j=>x i j/(N:ℝ)), floorWord s (P (x i))))).card≤
        (2*(M+2)+1)^(Fintype.card J) * (2*(K+1)+1)^(Fintype.card J) := by
  let U := (candidates (M+2) (gridIndex 1 (fun j=>x 0 j/(N:ℝ)))).image (clipWord r)
  let V := (candidates (K+1) (gridIndex 1 (P (x 0)))).image (clipWord s)
  have hNc : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hErr (i : Fin N) (j : J) : |x i j-(x 0 j+(i.val:ℝ)*z j)|≤1 := by
    have h := progression_error (fun k=>x k j) (z j) (N:ℝ)⁻¹ N (fun k hk=>hStep k hk j) i i.isLt.le
    exact h.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le)
      (inv_nonneg.mpr hNc.le)).trans_eq (mul_inv_cancel₀ hNc.ne'))
  have hF : (Finset.univ.image (fun i : Fin N=>
      (floorWord r (fun j=>x i j/(N:ℝ)),floorWord s (P (x i)))))⊆U×ˢV := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    apply Finset.mem_product.mpr
    refine ⟨?_,?_⟩
    · unfold U
      apply clipped_nearby_labels r (M+1)
      intro j
      have h1 := abs_add_le (x i j-(x 0 j+(i.val:ℝ)*z j)) ((i.val:ℝ)*z j)
      rw [show x i j-(x 0 j+(i.val:ℝ)*z j)+(i.val:ℝ)*z j=x i j-x 0 j by ring] at h1
      simp only [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ (i.val:ℝ) from Nat.cast_nonneg _)] at h1
      have h2 : (i.val:ℝ)*|z j|≤(N:ℝ)*(M:ℝ) :=
        mul_le_mul (by exact_mod_cast i.isLt.le) (hZ j) (abs_nonneg _) hNc.le
      rw [←sub_div,abs_div,abs_of_pos hNc]
      apply (div_le_iff₀ hNc).mpr
      push_cast
      have h3 : (1:ℝ)≤N := by exact_mod_cast hN
      nlinarith only [h1,h2,hErr i j,h3]
    · exact clipped_nearby_labels s K _ _ (hP (x i) (x 0) i.val (hErr i))
  refine (Finset.card_le_card hF).trans ?_
  rw [Finset.card_product]
  exact Nat.mul_le_mul
    (Finset.card_image_le.trans_eq (candidates_card (M+2) _))
    (Finset.card_image_le.trans_eq (candidates_card (K+1) _))

theorem near_path_fine_count
    (N r K : ℕ) (x : ℕ→J→ℝ) (z : J→ℝ) (hN : 0<N)
    (hStep : ∀ i<N,∀ j,|x (i+1) j-x i j-z j|≤(N:ℝ)⁻¹)
    (hBound : ∀ i<N,∀ j,-(r:ℝ)≤x i j ∧ x i j≤r)
    (j : J) (hz : 0 < |z j|) (hK : (3:ℝ)≤(K:ℝ)*|z j|) (b : GridWord J r) :
    (Finset.univ.filter (fun i : Fin N=>floorWord r (x i)=b)).card≤2*K+1 := by
  have hNc : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hErr (i : ℕ) (hi : i<N) : |x i j-(x 0 j+(i:ℝ)*z j)|≤1 := by
    have h := progression_error (fun k=>x k j) (z j) (N:ℝ)⁻¹ N (fun k hk=>hStep k hk j) i hi.le
    exact h.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le)
      (inv_nonneg.mpr hNc.le)).trans_eq (mul_inv_cancel₀ hNc.ne'))
  let U := Finset.univ.filter (fun i : Fin N=>floorWord r (x i)=b)
  have hSub : U.image Fin.val⊆(Finset.range N).filter (fun i=>⌊x i j⌋=(b j).val) := by
    intro i hi
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hi
    have hB : floorWord r (x l)=b := (Finset.mem_filter.mp hl).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l.isLt,?_⟩
    rw [←clipped_grid_matches r (x l) (hBound l l.isLt) j,hB]
  change U.card≤_
  rw [←Finset.card_image_of_injective U Fin.val_injective]
  exact (Finset.card_le_card hSub).trans
    (progression_label_multiplicity (fun i=>x i j) (z j) 1 N K hErr hz (by norm_num; exact hK) _)

end MultiplicativeConvolutions.DisplacementLabelCounting
