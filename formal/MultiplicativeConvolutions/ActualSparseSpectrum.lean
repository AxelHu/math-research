import MultiplicativeConvolutions.SparseLargeSpectrumCover
import MultiplicativeConvolutions.InfiniteSparseFourier
import Mathlib.Analysis.SpecificLimits.Basic

/-! The deterministic large-spectrum cover for the actual infinite
sparse law associated with the signed contraction clock. All phases
are material coin coefficients, and all backward ratios, terminal
bounds, and sine/cosine estimates attach directly to the law. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualSparseSpectrum
open Set Filter Topology Finset
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualSparsePhaseBounds
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.InfiniteSparseFourier
open MultiplicativeConvolutions.SparseLargeSpectrumCover

variable {m : ℕ}

def sparseWeights (s : Fin m→ℝ) (x : ℕ→Fin m) (Δ : ℝ) (active : Set ℕ) (n : ℕ) : ℝ := by
  classical
  exact if n∈active then Δ*prefixSlope s x n else 0

theorem sparseWeights_summable (s : Fin m→ℝ) (x : ℕ→Fin m) (hs : ∀ j,0 < |s j|)
    {a : ℝ} (ha : 0<a) (hA : ∀ j,a≤clockDuration s j) (Δ : ℝ) (active : Set ℕ) :
    Summable (fun n=>|sparseWeights s x Δ active n|) := by
  have hQ0 := (Real.exp_pos (-a)).le
  have hQ1 : Real.exp (-a)<1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  refine ((summable_geometric_of_lt_one hQ0 hQ1).mul_left |Δ|).of_nonneg_of_le
    (fun n=>abs_nonneg _) (fun n=>?_ )
  classical
  by_cases hn : n∈active
  · rw [sparseWeights,if_pos hn,abs_mul,prefix_abs_slope s hs,←Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    linarith only [elapsed_lower (clockDuration s) hA x n]
  · rw [sparseWeights,if_neg hn,abs_zero]; positivity

theorem round_bound {x A : ℝ} (N : ℕ) (h : |x|≤A) (hN : A+1/2≤(N:ℝ)) :
    round x∈Finset.Icc (-(N:ℤ)) N := by
  have H : |(round x:ℝ)|≤(N:ℝ) := by
    calc
      _ = |(round x:ℝ)-x+x| := by rw [sub_add_cancel]
      _ ≤ |(round x:ℝ)-x|+|x| := abs_add_le _ _
      _ ≤ A+1/2 := by
        rw [abs_sub_comm (round x:ℝ)]
        linarith only [abs_sub_round x,h]
      _ ≤ _ := hN
  exact Finset.mem_Icc.mpr (by exact_mod_cast (abs_le.mp H))

theorem actual_sparse_spectrum_cover
    (s : Fin m→ℝ) (x : ℕ→Fin m) (hs : ∀ j,0 < |s j|)
    {a b : ℝ} (ha : 0<a) (hA : ∀ j,a≤clockDuration s j) (hb : 0≤b)
    (hB : ∀ j,clockDuration s j≤b)
    {Δ R A δ θ u : ℝ} (hΔ : Δ≠0) (hR : 0<R) (hu0 : 0<u) (hu1 : u<1/2)
    (hθ0 : 0<θ) (hθ1 : θ≤1) (active : Set ℕ)
    {n k : ℕ} (hk : k≤n) (rep : Fin (n+1)→ℕ)
    (hMono : StrictMono rep) (hStart : rep 0=0)
    (hEnd : Real.log R≤((rep (Fin.last n)):ℝ)*a)
    (g : ℕ) (hGap : ∀ j : Fin n,rep j.succ-rep j.castSucc≤g)
    (sel : Finset (Fin (n+1))) (hSel : ∀ j∈sel,rep j∈active)
    (e f H Ninit Nterm : ℕ) (hE : selᶜ.card≤e)
    (hF : δ*Real.log R/(-Real.log (Real.cos (Real.pi*u)))≤f)
    (hCount : 2*(e+f)≤k)
    (hSmall : (1+Real.exp ((g:ℝ)*b))*u<1/2)
    (hRound : (1+Real.exp ((g:ℝ)*b))*(1/2)+1/2≤(H:ℝ))
    (hInitB : A*R*|Δ|+1/2≤(Ninit:ℝ)) (hTermB : A*|Δ|+1/2≤(Nterm:ℝ)) :
    ∃ bins : Finset ℤ,
      (bins.card:ℝ)≤(2*(Nterm:ℝ)+1)*(2*(H:ℝ)+1)^k*((1+θ)^n/θ^k) ∧
      ∀ ξ,|ξ|≤A*R → R^(-δ)<‖infiniteFourier (sparseWeights s x Δ active) ξ‖ →
        ∃ z∈bins,|ξ-(z:ℝ)/Δ|≤1/(2*|Δ|) := by
  classical
  let Q := sparseWeights s x Δ active
  let phase (ξ : ℝ) (j : Fin (n+1)) := sparsePhase s x Δ ξ (rep j)
  let rat (j : Fin n) := backwardsMultiplier s x (rep j.castSucc) (rep j.succ)
  let U := {ξ : ℝ | |ξ|≤A*R}
  let ini := Finset.Icc (-(Ninit:ℤ)) Ninit
  let ter := Finset.Icc (-(Nterm:ℤ)) Nterm
  have hFirst (ξ : ℝ) : phase ξ 0=ξ*Δ := by simp [phase,sparsePhase,hStart,prefixSlope]
  have hIni (ξ : ℝ) (hξ : ξ∈U) : round (phase ξ 0)∈ini := by
    rw [hFirst]
    exact round_bound Ninit (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hξ (abs_nonneg _)) hInitB
  have hTer (ξ : ℝ) (hξ : ξ∈U) : round (phase ξ (Fin.last n))∈ter :=
    round_bound Nterm (sparse_terminal_bound s x hs hA hR hξ hEnd) hTermB
  have hFourier (ξ : ℝ) (_ : ξ∈U) :
      ‖infiniteFourier Q ξ‖≤∏ j∈sel,|Real.cos (Real.pi*phase ξ j)| := by
    have HH := infinite_selected_cosine_factors Q (sparseWeights_summable s x hs ha hA Δ active) ξ (sel.image rep)
    rw [Finset.prod_image (fun i _ j _ h=>hMono.injective h)] at HH
    refine HH.trans_eq (Finset.prod_congr rfl fun j hj=>?_ )
    dsimp [Q,phase]
    rw [sparseWeights,if_pos (hSel j hj),sparsePhase]
    congr 2
    ring
  have hPh (ξ : ℝ) (_ : ξ∈U) (j : Fin n) :
    phase ξ j.castSucc=rat j*phase ξ j.succ :=
    sparsePhase_ratio s x hs Δ ξ (rep j.castSucc) (rep j.succ)
  have hC (j : Fin n) : |rat j|≤Real.exp ((g:ℝ)*b) := by
    have h := sparse_backwards_ratio_bound s x hs hB (hMono.monotone (Fin.castSucc_le_succ j))
    exact h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hGap j) hb))
  obtain ⟨bins,hBins,hCover⟩ := cover_sparse_large_spectrum hk U (fun ξ=>‖infiniteFourier Q ξ‖)
    phase rat sel ini ter hIni hTer hFourier hPh hΔ (fun ξ _=>hFirst ξ)
    hu0 hu1 hR hC hSmall e f H hE hF hCount hRound hθ0 hθ1
  have hTerCard : (ter.card:ℝ)≤2*(Nterm:ℝ)+1 := by
    have H : ter.card≤2*Nterm+1 := by dsimp [ter]; rw [Int.card_Icc]; omega
    exact_mod_cast H
  refine ⟨bins,hBins.trans ?_,fun ξ hξ hL=>hCover ξ hξ hL⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTerCard (by positivity)) (by positivity)

end MultiplicativeConvolutions.ActualSparseSpectrum
