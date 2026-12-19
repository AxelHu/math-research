import MultiplicativeConvolutions.SpareLawResampling

/-! The spare noise only reads the revealed signed contraction and
activity flag. It does not read the canonical letter or the rest of
the block. A bounded extension makes the noise measurable on the
entire label space, including labels outside the actual support. -/
noncomputable section
namespace MultiplicativeConvolutions.RevealedLabelSparseNoise
open Set Finset Filter Topology MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualSparseSpectrum
open MultiplicativeConvolutions.FairCoinFourier
open MultiplicativeConvolutions.InfiniteSparseFourier

abbrev Calendar := ℕ→ℝ×Bool

def reveal {m : ℕ} (s : Fin m→ℝ) (G : Set (Fin m)) (w : ℕ→Fin m) : Calendar := by
  classical
  exact fun j=>(s (w j),decide (w j∈G))

theorem measurable_reveal {m : ℕ} (s : Fin m→ℝ) (G : Set (Fin m)) : Measurable (reveal s G) := by
  classical
  exact measurable_pi_lambda _ (fun j=>
    (measurable_of_countable (fun i : Fin m=>(s i,decide (i∈G)))).comp (measurable_pi_apply j))

def clipped (q z : ℝ) : ℝ := max (-q) (min q z)

theorem abs_clipped_le {q : ℝ} (hq : 0≤q) (z : ℝ) : |clipped q z|≤q :=
  abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hq) (min_le_left _ _)⟩

theorem clipped_eq {q z : ℝ} (h : |z|≤q) : clipped q z=z := by
  rw [clipped,min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

def labelWeight (q Δ : ℝ) (L : Calendar) (n : ℕ) : ℝ :=
  if (L n).2 then Δ*(∏ j∈Finset.range n,clipped q (L j).1) else 0

theorem measurable_labelWeight (q Δ : ℝ) (n : ℕ) :
    Measurable (fun L : Calendar=>labelWeight q Δ L n) := by
  exact Measurable.ite
    ((measurable_snd.comp (measurable_pi_apply n)) (measurableSet_singleton true))
    (measurable_const.mul (Finset.measurable_prod _ (fun j _=>measurable_const.max
      (measurable_const.min (measurable_fst.comp (measurable_pi_apply j))))))
    measurable_const

theorem labelWeight_bound {q : ℝ} (hq : 0≤q) (Δ : ℝ) (L : Calendar) (n : ℕ) :
    |labelWeight q Δ L n|≤|Δ| * q^n := by
  by_cases hn : (L n).2
  · rw [labelWeight,if_pos hn,abs_mul,Finset.abs_prod]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    conv_rhs => rw [←Finset.card_range n,←Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _=>abs_nonneg _) (fun _ _=>abs_clipped_le hq _)
  · rw [labelWeight,if_neg hn,abs_zero]
    positivity

def labelNoise (q Δ : ℝ) (p : Calendar×(ℕ→Fin 2)) : ℝ :=
  sparseSeries (labelWeight q Δ p.1) p.2

theorem measurable_labelNoise {q : ℝ} (hq : 0≤q) (hq1 : q<1) (Δ : ℝ) : Measurable (labelNoise q Δ) := by
  let f (n : ℕ) (p : Calendar×(ℕ→Fin 2)) := coin (labelWeight q Δ p.1 n) (p.2 n)
  have hf (n : ℕ) : Measurable (f n) := by
    have hm : Measurable (fun p : Calendar×(ℕ→Fin 2)=>p.2 n) := (measurable_pi_apply n).comp measurable_snd
    exact Measurable.ite (hm (measurableSet_singleton 0)) measurable_const
      ((measurable_labelWeight q Δ n).comp measurable_fst)
  have hSum (p : Calendar×(ℕ→Fin 2)) : Summable (fun n=>f n p) := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hq hq1).mul_left |Δ|)
    intro n
    by_cases hx : p.2 n=0
    · simp only [f,coin,hx,if_true,norm_zero]; positivity
    · simpa only [f,coin,hx,if_false,Real.norm_eq_abs] using labelWeight_bound hq Δ p.1 n
  change Measurable (fun p=>∑' n,f n p)
  exact measurable_of_tendsto_metrizable (f:=fun n p=>∑ i∈Finset.range n,f i p)
    (fun n=>Finset.measurable_sum _ (fun i _=>hf i))
    (tendsto_pi_nhds.mpr fun p=>(hSum p).hasSum.tendsto_sum_nat)

theorem labelWeight_reveal {m : ℕ} (s : Fin m→ℝ) (hs : ∀ j,0< |s j|)
    {a : ℝ} (hA : ∀ j,a≤clockDuration s j) (G : Set (Fin m)) (Δ : ℝ) (w : ℕ→Fin m) (n : ℕ) :
    labelWeight (Real.exp (-a)) Δ (reveal s G w) n=sparseWeights s w Δ {j | w j∈G} n := by
  classical
  have H (i : Fin m) : |s i|≤Real.exp (-a) := by
    rw [←Real.exp_log (hs i),Real.exp_le_exp]
    have H' := hA i
    dsimp [clockDuration] at H'
    linarith only [H']
  by_cases hn : w n∈G <;> simp [labelWeight,reveal,hn,sparseWeights,prefixSlope,clipped_eq (H _)]

theorem labelNoise_reveal {m : ℕ} (s : Fin m→ℝ) (hs : ∀ j,0< |s j|)
    {a : ℝ} (hA : ∀ j,a≤clockDuration s j) (G : Set (Fin m)) (Δ : ℝ) (w : ℕ→Fin m) (x : ℕ→Fin 2) :
    labelNoise (Real.exp (-a)) Δ (reveal s G w,x)=sparseSeries (sparseWeights s w Δ {j | w j∈G}) x := by
  unfold labelNoise
  congr 1
  exact funext (labelWeight_reveal s hs hA G Δ w)

end MultiplicativeConvolutions.RevealedLabelSparseNoise
