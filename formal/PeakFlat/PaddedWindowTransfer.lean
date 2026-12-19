import PeakFlat.CentralTransferSandwich

/-! A window containing a full central block may have an arbitrary
amount of unweighted padding on either side. Its rank-one error
does not increase under such padding. -/
noncomputable section
namespace PeakFlat.PaddedWindowTransfer
open PeakFlat.LabeledPhaseTransfer PeakFlat.CentralTransferSandwich PeakFlat.FiniteTransferResidual
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

def shiftedClip (A : ℤ→X→L[ℂ] X) (P : X→L[ℂ] X) (r offset : ℕ) (n : ℕ) :=
  if r+1≤((↑(offset+(2*r+1)):ℤ)-n).natAbs then P else A ((↑(offset+(2*r+1)):ℤ)-n)

theorem const_products_independent_of_clock (P : X→L[ℂ] X) (t r : ℕ) :
    products (fun _=>P) t r=products (fun _=>P) 0 r := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih => simp only [products,ih (t+1),ih (0+1)]

theorem shifted_clip_padded_exact (A : ℤ→X→L[ℂ] X) (P : X→L[ℂ] X)
    (r offset pre post : ℕ) (hStart : pre≤offset) :
    products (shiftedClip A P r offset) pre ((offset-pre)+(4*r+3)+post) =
      (products (fun _=>P) 0 (offset-pre)).comp ((products (clipped A P r) 0 (4*r+3)).comp
        (products (fun _=>P) 0 post)) := by
  let B := shiftedClip A P r offset
  have he : pre+(offset-pre)=offset := by omega
  change products B pre (offset-pre+(4*r+3)+post)=_
  rw [Nat.add_assoc,products_concat B pre (offset-pre) ((4*r+3)+post),he,
    products_concat B offset (4*r+3) post]
  congr 1
  · rw [←const_products_independent_of_clock P pre]
    apply products_congr_window
    intro j hj
    unfold B shiftedClip
    apply if_pos
    apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs,abs_of_nonneg (by push_cast; omega :
      0 ≤ ((↑(offset+(2*r+1)):ℤ)-↑(pre+j)))]
    push_cast
    omega
  · congr 1
    · suffices h : ∀ n,products B offset n=products (clipped A P r) 0 n from h _
      intro n
      induction n generalizing offset with
      | zero => rfl
      | succ n ih =>
        -- Prove translation invariance at an arbitrary offset inside the block.
        clear ih
        have hShift (t n : ℕ) :
            products B (offset+t) n=products (clipped A P r) t n := by
          induction n generalizing t with
          | zero => rfl
          | succ n ih =>
            rw [products,products,show offset+t+1=offset+(t+1) by omega,ih (t+1)]
            congr 1
            unfold B shiftedClip clipped
            have H : ((↑(offset+(2*r+1)):ℤ)-↑(offset+t))=(((2*r+1:ℕ):ℤ)-t) := by
              push_cast
              ring
            simp only [H,raw]
        simpa only [add_zero] using hShift 0 (n+1)
    · rw [←const_products_independent_of_clock P (offset+(4*r+3)) post]
      apply products_congr_window
      intro j hj
      unfold B shiftedClip
      apply if_pos
      apply Int.ofNat_le.mp
      rw [Int.natCast_natAbs,abs_of_nonpos (by push_cast; omega :
        ((↑(offset+(2*r+1)):ℤ)-↑(offset+(4*r+3)+j))≤0)]
      push_cast
      omega

theorem padded_rank_one_error
    (P proj B : X→L[ℂ] X) (θ : ℂ) (hP : ‖P‖≤1)
    (hL : P.comp proj=proj) (hR : proj.comp P=proj)
    (u v : ℕ) (δ : ℝ) (hB : ‖B-θ • proj‖≤δ) :
    ‖(products (fun _=>P) 0 u).comp (B.comp (products (fun _=>P) 0 v))-θ • proj‖≤δ := by
  let Q n := products (fun _=>P) 0 n
  have Hleft (n : ℕ) : (Q n).comp proj=proj := by
    induction n with
    | zero => simp [Q,products]
    | succ n ih =>
        unfold Q at ih ⊢
        rw [products,const_products_independent_of_clock P 1 n,ContinuousLinearMap.comp_assoc,ih,hL]
  have Hright (n : ℕ) : proj.comp (Q n)=proj := by
    induction n with
    | zero => simp [Q,products]
    | succ n ih =>
        unfold Q at ih ⊢
        rw [products,const_products_independent_of_clock P 1 n,←ContinuousLinearMap.comp_assoc,hR,ih]
  have he : (Q u).comp (B.comp (Q v))-θ • proj =
      (Q u).comp ((B-θ • proj).comp (Q v)) := by
    rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.smul_comp,Hright,
      ContinuousLinearMap.comp_sub,ContinuousLinearMap.comp_smul,Hleft]
  rw [he]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (products_norm_le_one _ (fun _=>hP) _ _)).trans
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right
        (norm_nonneg _) (products_norm_le_one _ (fun _=>hP) _ _)).trans hB)))

#print axioms shifted_clip_padded_exact
#print axioms padded_rank_one_error
end PeakFlat.PaddedWindowTransfer
