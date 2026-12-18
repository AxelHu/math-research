import MultiplicativeConvolutions.CalendarFourierContinuity

/-! The original affine code is its true signed-prefix weighted
translation series. Choosing the canonical block or its reversal
changes the code by exactly the designated sparse coin series. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualSpareSeriesSplit
open Set Filter Topology Finset
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.ActualSparseSpectrum
open MultiplicativeConvolutions.InfiniteSparseFourier
open MultiplicativeConvolutions.FairCoinFourier

variable {m : ℕ} {E : Set ℝ}

theorem abs_prefixSlope_le_geometric (s : Fin m→ℝ) (hs : ∀ i,0< |s i|)
    {a : ℝ} (ha : ∀ i,a≤clockDuration s i) (w : ℕ→Fin m) (n : ℕ) :
    |prefixSlope s w n|≤(Real.exp (-a))^n := by
  rw [prefix_abs_slope s hs,←Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by linarith only [elapsed_lower (clockDuration s) ha w n])

theorem weighted_shift_summable (s : Fin m→ℝ) (hs : ∀ i,0< |s i|)
    {a : ℝ} (ha0 : 0<a) (ha : ∀ i,a≤clockDuration s i)
    (w : ℕ→Fin m) (z : ℕ→ℝ) {D : ℝ} (hz : ∀ j,|z j|≤D) :
    Summable (fun j=>prefixSlope s w j*z j) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (Real.exp_pos (-a)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha0))).mul_left D) ?_
  intro n
  rw [Real.norm_eq_abs,abs_mul,mul_comm D]
  exact mul_le_mul (abs_prefixSlope_le_geometric s hs ha w n) (hz n) (abs_nonneg _) (by positivity)

theorem prefix_wordMap_zero_sum (C : CodingData E m) (b s : Fin m→ℝ)
    (h : ∀ i z,(C.S i).map z=b i+s i*z) (w : ℕ→Fin m) (n : ℕ) :
    wordMap C.S n w 0=∑ j∈Finset.range n,prefixSlope s w j*b (w j) := by
  induction n with
  | zero => simp [wordMap]
  | succ n ih =>
    rw [prefix_end,prefix_affine C b s h w n ((C.S (w n)).map 0) 0,ih,Finset.sum_range_succ,h]
    simp

theorem code_eq_translation_series (C : CodingData E m) (b s : Fin m→ℝ)
    (h : ∀ i z,(C.S i).map z=b i+s i*z) (hs : ∀ i,0< |s i|)
    {a : ℝ} (ha0 : 0<a) (ha : ∀ i,a≤clockDuration s i) (w : ℕ→Fin m) :
    C.code w=∑' j,prefixSlope s w j*b (w j) := by
  let D := ∑ j, |b j|
  have hSb := weighted_shift_summable s hs ha0 ha w (fun j=>b (w j)) (D:=D)
    (fun j=>Finset.single_le_sum (f:=fun j=>|b j|) (fun _ _=>abs_nonneg _) (Finset.mem_univ (w j)))
  have hRem (n : ℕ) :
      (∑ j∈Finset.range n,prefixSlope s w j*b (w j)) =
        C.code w-prefixSlope s w n*C.code (fun j=>w (n+j)) := by
    have E := (code_at_prefix C w n).trans
      (prefix_affine C b s h w n (C.code (fun j=>w (n+j))) 0)
    rw [prefix_wordMap_zero_sum C b s h,sub_zero] at E
    linarith only [E]
  have hP : ∀ w : ℕ→Fin m, |C.code w|≤C.D+|C.center| := by
    intro v
    have H := C.diameter_bound _ (C.code_mem v) _ C.center_mem
    rw [Real.dist_eq] at H
    calc
      _ = |(C.code v-C.center)+C.center| := by congr 1; ring
      _ ≤ |C.code v-C.center|+|C.center| := abs_add_le _ _
      _ ≤ _ := by gcongr
  have hT : Tendsto (fun n=>prefixSlope s w n*C.code (fun j=>w (n+j))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun n=>(Real.exp (-a))^n*(C.D+|C.center|))
    · exact Filter.Eventually.of_forall (fun n=>by
        rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_mul (abs_prefixSlope_le_geometric s hs ha w n) (hP _) (abs_nonneg _) (by positivity))
    · have HT := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-a)).le
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha0))).mul_const (C.D+|C.center|)
      simpa only [zero_mul] using HT
  have hPart := hSb.hasSum.tendsto_sum_nat
  have hT' : Tendsto (fun n=>C.code w-prefixSlope s w n*C.code (fun j=>w (n+j))) atTop (𝓝 (C.code w)) := by
    simpa only [sub_zero] using hT.const_sub (C.code w)
  simp_rw [hRem] at hPart
  exact tendsto_nhds_unique hT' hPart

def pickedWord (canonical alternate : Fin m→Fin m) (w : ℕ→Fin m) (x : ℕ→Fin 2) (j : ℕ) : Fin m :=
  if x j=0 then canonical (w j) else alternate (w j)

theorem code_exact_spare_split (C : CodingData E m) (b s : Fin m→ℝ)
    (h : ∀ i z,(C.S i).map z=b i+s i*z) (hs : ∀ i,0< |s i|)
    {a : ℝ} (ha0 : 0<a) (ha : ∀ i,a≤clockDuration s i)
    (canonical alternate : Fin m→Fin m) (active : Set (Fin m)) [DecidablePred (·∈active)] (Δ : ℝ)
    (hSc : ∀ i,s (canonical i)=s i) (hSa : ∀ i,s (alternate i)=s i)
    (hT : ∀ i,b (alternate i)=b (canonical i)+(if i∈active then Δ else 0))
    (w : ℕ→Fin m) (x : ℕ→Fin 2) :
    C.code (pickedWord canonical alternate w x)=
      C.code (fun j=>canonical (w j))+
        sparseSeries (sparseWeights s w Δ {j | w j∈active}) x := by
  classical
  let A := sparseWeights s w Δ {j | w j∈active}
  let u := pickedWord canonical alternate w x
  let v := fun j=>canonical (w j)
  have hS₁ (j : ℕ) : s (u j)=s (w j) := by
    dsimp [u,pickedWord]
    by_cases hx : x j=0 <;> simp [hx,hSc,hSa]
  have hP₁ (j : ℕ) : prefixSlope s u j=prefixSlope s w j := by
    simp only [prefixSlope,hS₁]
  have hP₂ (j : ℕ) : prefixSlope s v j=prefixSlope s w j := by
    simp only [prefixSlope,v,hSc]
  have hTerm (j : ℕ) :
      prefixSlope s u j*b (u j)=prefixSlope s v j*b (v j)+coin (A j) (x j) := by
    rw [hP₁,hP₂]
    by_cases hx : x j=0
    · simp [u,v,pickedWord,hx,coin]
    · have H := hT (w j)
      simp only [u,v,pickedWord,hx,if_false,coin,H,A,sparseWeights]
      by_cases hActive : w j∈active
      · simp [hActive]; ring
      · simp [hActive]
  let D := ∑ j,|b j|
  have hV := weighted_shift_summable s hs ha0 ha v (fun j=>b (v j)) (D:=D)
    (fun j=>Finset.single_le_sum (f:=fun j=>|b j|) (fun _ _=>abs_nonneg _) (Finset.mem_univ (v j)))
  have hA : Summable (fun j=>|A j|) := sparseWeights_summable s w hs ha0 ha Δ _
  have hAx : Summable (fun j=>coin (A j) (x j)) := Summable.of_norm_bounded hA (fun j=>by
    by_cases h : x j=0 <;> simp [coin,h,Real.norm_eq_abs])
  change C.code u=C.code v+sparseSeries A x
  rw [code_eq_translation_series C b s h hs ha0 ha u,code_eq_translation_series C b s h hs ha0 ha v]
  simp only [hTerm,sparseSeries,hV.tsum_add hAx]

end MultiplicativeConvolutions.ActualSpareSeriesSplit
