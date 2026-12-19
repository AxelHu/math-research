import MultiplicativeConvolutions.DirectionalTaylorRemainder

/-! Local Taylor remainder: the function only needs regularity on an open
neighborhood of the segment on which the remainder is evaluated. -/
noncomputable section
namespace MultiplicativeConvolutions.LocalDirectionalTaylor
open Set Filter Topology Finset
open MultiplicativeConvolutions.DirectionalTaylorRemainder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem iteratedDeriv_along_open (f : E→ℝ) (x v : E) {n : ℕ}
    {Ω : Set E} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ n f Ω)
    (t : ℝ) (ht : x+t • v∈Ω) :
    iteratedDeriv n (fun s : ℝ=>f (x+s • v)) t =
      iteratedFDeriv ℝ n f (x+t • v) (fun _=>v) := by
  let L : ℝ→L[ℝ] E := (1 : ℝ→L[ℝ] ℝ).smulRight v
  let F (z : E) := f (x+z)
  let U := (fun z : E=>x+z) ⁻¹' Ω
  have hU : IsOpen U := hΩ.preimage (continuous_const.add continuous_id)
  have hLU : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have hF : ContDiffOn ℝ n F U :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ h=>h)
  have htU : L t∈U := ht
  have eq : (fun s : ℝ=>f (x+s • v)) = F ∘ L := rfl
  rw [eq,iteratedDeriv_eq_iteratedFDeriv,
    ←iteratedFDerivWithin_of_isOpen n hLU (show t∈L ⁻¹' U from htU),
    L.iteratedFDerivWithin_comp_right hF hU.uniqueDiffOn hLU.uniqueDiffOn htU le_rfl,
    iteratedFDerivWithin_of_isOpen n hU htU]
  have hD : iteratedFDeriv ℝ n F (L t)=iteratedFDeriv ℝ n f (x+t • v) :=
    iteratedFDeriv_comp_add_left n x (L t)
  rw [hD]
  simp [L,ContinuousMultilinearMap.compContinuousLinearMap_apply]

theorem directional_taylor_remainder_on (f : E→ℝ) (x v : E) {M : ℕ}
    {Ω : Set E} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ (M+1:ℕ) f Ω)
    (hSeg : ∀ t∈Set.Icc (0:ℝ) 1,x+t • v∈Ω) {L : ℝ}
    (hL : ∀ t∈Set.Icc (0:ℝ) 1,‖iteratedFDeriv ℝ (M+1) f (x+t • v)‖≤L) :
    ‖f (x+v)-taylorDiagonal f M x v‖ ≤ L*‖v‖^(M+1)/(M.factorial:ℝ) := by
  let g (t : ℝ) := f (x+t • v)
  let S := Set.Icc (0:ℝ) 1
  have hgAt (t : ℝ) (ht : t∈S) : ContDiffAt ℝ (M+1:ℕ) g t :=
    ((hf _ (hSeg t ht)).contDiffAt (hΩ.mem_nhds (hSeg t ht))).comp t
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
  have hG : ContDiffOn ℝ (M+1:ℕ) g S := fun t ht=>(hgAt t ht).contDiffWithinAt
  have hD (n : ℕ) (hn : n≤M+1) (t : ℝ) (ht : t∈S) :
      iteratedDerivWithin n g S t=iteratedFDeriv ℝ n f (x+t • v) (fun _=>v) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((hgAt t ht).of_le (by exact_mod_cast hn)) ht]
    exact iteratedDeriv_along_open f x v hΩ (hf.of_le (by exact_mod_cast hn)) t (hSeg t ht)
  have hd (t : ℝ) (ht : t∈S) :
      ‖iteratedDerivWithin (M+1) g S t‖≤L*‖v‖^(M+1) := by
    rw [hD _ le_rfl t ht]
    refine ((iteratedFDeriv ℝ (M+1) f (x+t • v)).le_opNorm _).trans ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (hL t ht) (by positivity)
  have eq (n : ℕ) (hn : n≤M) :
      taylorWithinEval g n S 0 1=taylorDiagonal f n x v := by
    induction n with
    | zero =>
      simp [taylorDiagonal,g,iteratedFDeriv_zero_apply]
    | succ n ih =>
      rw [taylorWithinEval_succ,ih (n.le_succ.trans hn)]
      simp only [taylorDiagonal, sub_zero, one_pow, mul_one, smul_eq_mul]
      rw [hD _ (hn.trans (Nat.le_succ _)) 0 (by simp [S]),zero_smul,add_zero]
      conv_rhs => rw [Finset.sum_range_succ]
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have R := taylor_mean_remainder_bound (f:=g) (n:=M) (a:=0) (b:=1) (x:=1)
    zero_le_one hG (by norm_num) hd
  rw [eq M le_rfl] at R
  simpa [g] using R


end MultiplicativeConvolutions.LocalDirectionalTaylor
