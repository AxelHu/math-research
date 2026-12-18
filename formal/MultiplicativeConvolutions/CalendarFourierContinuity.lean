import MultiplicativeConvolutions.SparseFourierBoxes
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Joint continuity of the actual sparse Fourier integrals in the
frequency and the original address/calendar. Uniform geometric
summability controls the entire tail, then dominated convergence
handles the infinite independent coin law. -/
noncomputable section
namespace MultiplicativeConvolutions.CalendarFourierContinuity
open Set Filter Topology Finset MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualSparseSpectrum
open MultiplicativeConvolutions.InfiniteSparseFourier
open MultiplicativeConvolutions.FairCoinFourier
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.SparseFourierBoxes

variable {r : ℕ}

theorem continuous_prefixSlope (s : Fin r→ℝ) (n : ℕ) :
    Continuous (fun x : ℕ→Fin r=>prefixSlope s x n) := by
  exact continuous_finset_prod _ (fun j _=>(continuous_of_discreteTopology (f:=s)).comp (continuous_apply j))

theorem continuous_actualSparseWeight (s : Fin r→ℝ) (Δ : ℝ) (active : Set (Fin r)) (n : ℕ) :
    Continuous (fun x : ℕ→Fin r=>sparseWeights s x Δ {i | x i∈active} n) := by
  classical
  let mark (j : Fin r) : ℝ := if j∈active then Δ else 0
  have H := ((continuous_of_discreteTopology (f:=mark)).comp (continuous_apply n)).mul
    (continuous_prefixSlope s n)
  convert H using 1
  ext x
  by_cases hx : x n∈active <;> simp [sparseWeights,mark,hx]

theorem continuous_actualSparseSeries (s : Fin r→ℝ) (hs : ∀ j,0 < |s j|)
    {a : ℝ} (ha : 0<a) (hA : ∀ j,a≤clockDuration s j) (Δ : ℝ) (active : Set (Fin r)) :
    Continuous (fun p : (ℕ→Fin r)×(ℕ→Fin 2)=>
      sparseSeries (sparseWeights s p.1 Δ {i | p.1 i∈active}) p.2) := by
  classical
  let q := Real.exp (-a)
  have hq : q<1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have hq0 : 0≤q := (Real.exp_pos _).le
  refine continuous_tsum (u:=fun n=>|Δ| *q^n) ?_
    ((summable_geometric_of_lt_one hq0 hq).mul_left _) ?_
  · intro n
    let mark (j : Fin 2) : ℝ := if j=0 then 0 else 1
    have hz : Continuous (fun p : (ℕ→Fin r)×(ℕ→Fin 2)=>p.2 n) :=
      (continuous_apply n).comp continuous_snd
    have he := ((continuous_of_discreteTopology (f:=mark)).comp hz).mul
      ((continuous_actualSparseWeight s Δ active n).comp continuous_fst)
    have E : (fun p : (ℕ→Fin r)×(ℕ→Fin 2)=>
        coin (sparseWeights s p.1 Δ {i | p.1 i∈active} n) (p.2 n)) =
        (fun p=>mark (p.2 n)*sparseWeights s p.1 Δ {i | p.1 i∈active} n) := by
      ext p
      by_cases hp : p.2 n=0 <;> simp [coin,mark,hp]
    rw [E]
    exact he
  · intro n p
    have hB : |sparseWeights s p.1 Δ {i | p.1 i∈active} n|≤|Δ| *q^n := by
      by_cases hn : p.1 n∈active
      · have hn' : n∈{i | p.1 i∈active} := hn
        rw [sparseWeights,if_pos hn',abs_mul,prefix_abs_slope s hs,←Real.exp_nat_mul]
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
        linarith only [elapsed_lower (clockDuration s) hA p.1 n]
      · have hn' : n∉{i | p.1 i∈active} := hn
        rw [sparseWeights,if_neg hn',abs_zero]
        positivity
    by_cases hp : p.2 n=0
    · simp only [coin,hp,if_true,norm_zero]; positivity
    · simpa only [coin,hp,if_false,Real.norm_eq_abs] using hB

theorem continuous_calendar_fourier (s : Fin r→ℝ) (hs : ∀ j,0 < |s j|)
    {a : ℝ} (ha : 0<a) (hA : ∀ j,a≤clockDuration s j) (Δ : ℝ) (active : Set (Fin r)) :
    Continuous (fun p : (ℕ→Fin r)×ℝ=>
      infiniteFourier (sparseWeights s p.1 Δ {i | p.1 i∈active}) p.2) := by
  have hS := continuous_actualSparseSeries s hs ha hA Δ active
  let f (p : (ℕ→Fin r)×ℝ) (x : ℕ→Fin 2) :=
    phase (p.2*sparseSeries (sparseWeights s p.1 Δ {i | p.1 i∈active}) x)
  have hC : ∀ p,Continuous (f p) := fun p=>
    phase_continuous.comp (continuous_const.mul (hS.comp (continuous_const.prodMk continuous_id)))
  have hx (x : ℕ→Fin 2) : Continuous (fun p=>f p x) :=
    phase_continuous.comp (continuous_snd.mul (hS.comp (continuous_fst.prodMk continuous_const)))
  rw [continuous_iff_continuousAt]
  intro p
  apply continuousAt_of_dominated (μ:=law fair) (F:=f) (bound:=fun _=>1)
  · exact Filter.Eventually.of_forall (fun p=>(hC p).measurable.aestronglyMeasurable)
  · exact Filter.Eventually.of_forall (fun q=>ae_of_all _ (fun x=>by change ‖phase _‖≤1; rw [phase_norm]))
  · exact integrable_const _
  · exact ae_of_all _ (fun x=>(hx x).continuousAt)

theorem continuous_product_calendar_fourier {I : Type*} [Fintype I]
    (r : I→ℕ) (s : ∀ i,Fin (r i)→ℝ) (hs : ∀ i j,0 < |s i j|)
    {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (Δ : I→ℝ) (active : ∀ i,Set (Fin (r i))) :
    Continuous (fun p : (∀ i,ℕ→Fin (r i))×(I→ℝ)=>
      productSparseFourier (fun i=>sparseWeights (s i) (p.1 i) (Δ i) {j | p.1 i j∈active i}) p.2) := by
  simp_rw [productSparseFourier_factor]
  apply continuous_finset_prod _
  intro i _
  have h1 : Continuous (fun p : (∀ i,ℕ→Fin (r i))×(I→ℝ)=>p.1 i) :=
    (continuous_apply i).comp continuous_fst
  have h2 : Continuous (fun p : (∀ i,ℕ→Fin (r i))×(I→ℝ)=>p.2 i) :=
    (continuous_apply i).comp continuous_snd
  exact (continuous_calendar_fourier (s i) (hs i) ha (hA i) (Δ i) (active i)).comp
    (h1.prodMk h2)

end MultiplicativeConvolutions.CalendarFourierContinuity
