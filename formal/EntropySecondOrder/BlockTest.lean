import EntropySecondOrder.FiniteTest
import EntropyIncrements.GaussData

/-!
# Averaging the score of the sum over omitted coordinates

The average is an admissible test of the retained signal in every
Hermite mode. The argument uses the same Gaussian noise in each summand
of the conditional average.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped RealInnerProductSpace Topology
open EntropyIncrements.Gauss EntropyIncrements.Gauss.Chaos

namespace EntropySecondOrder
open Normal Modes

open EntropyIncrements

open EntropyIncrements.Gauss.Correlated

section Average
variable {Ω : Type*} [Fintype Ω] (S : Signal Ω) {f : Ω → ℝ → ℝ}

theorem Signal.mean_toLp (hf : ∀ i, MemLp (f i) 2 std) :
    S.mean (fun i => (hf i).toLp _) = (avg_mem S.w hf).toLp _ := by
  classical
  have h (s : Finset Ω) : ⇑(∑ i ∈ s, S.w i • (hf i).toLp _) =ᵐ[std]
      fun x => ∑ i ∈ s, S.w i * f i x := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [sum_empty]
      exact Lp.coeFn_zero _ _ _
    | @insert i s hi ih =>
      simp only [sum_insert hi]
      filter_upwards [Lp.coeFn_add (S.w i • (hf i).toLp _) (∑ j ∈ s, S.w j • (hf j).toLp _),
        Lp.coeFn_smul (S.w i) ((hf i).toLp _), (hf i).coeFn_toLp, ih] with x ha hb hc hd
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb
      rw [ha, hb, hc, hd]
  exact Lp.ext ((h univ).trans (avg_mem S.w hf).coeFn_toLp.symm)

theorem inner_norm2 {g : ℝ → ℝ} (hg : MemLp g 2 std) :
    ⟪hg.toLp g,hg.toLp g⟫ = norm2 g := by
  rw [inner_toLp, norm2]
  simp only [sq]

theorem Signal.pair_toLp (hf : ∀ i, MemLp (f i) 2 std) :
    S.pair (fun i => (hf i).toLp _) (fun i => (hf i).toLp _) = energy S.w f :=
  sum_congr rfl fun i _ => congrArg (S.w i * ·) (inner_norm2 (hf i))

end Average

namespace Block
variable {I : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*}
  [∀ i, Fintype (Ω i)] {w : ∀ i, Ω i → ℝ}
  (hw : ∀ i x, 0 < w i x) (hs : ∀ i, ∑ x, w i x = 1)
  (X : ∀ i, Ω i → ℝ) (A : Finset I)

def signal : Signal (∀ i, Ω i) :=
  ⟨Gauss.weight w, blockSum X A, weight_pos hw, weight_sum hs⟩

def family (t : ℝ) (a : ∀ i, Ω i) : H :=
  (project_mem w A
    (sample_memLp _ (blockSum X univ) (weight_pos hw) (weight_sum hs) t) a).toLp _

omit [∀ i, Fintype (Ω i)] in
theorem keep_sum (a b : ∀ i, Ω i) :
    blockSum X univ (A.piecewise a b) = blockSum X A a + blockSum X Aᶜ b := by
  rw [blockSum_split X A]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [piecewise_eq_of_mem _ _ _ hi]
  · refine sum_congr rfl fun i hi => ?_
    rw [piecewise_eq_of_notMem _ _ _ (mem_compl.mp hi)]

theorem admissible (t : ℝ) :
    ((signal hw hs X A).table t).Test (family hw hs X A t) := by
  let φ (x : ℝ) := ∑ b, Gauss.weight w b *
    score (Gauss.weight w) (blockSum X univ) t (x + exp t * blockSum X Aᶜ b)
  intro k
  apply (signal hw hs X A).modes_test t k φ
  intro a
  refine (project_mem w A
    (sample_memLp _ (blockSum X univ) (weight_pos hw) (weight_sum hs) t) a).coeFn_toLp.trans ?_
  refine Eventually.of_forall fun g => sum_congr rfl fun b _ => ?_
  simp only [sample, keep_sum, signal, mul_add, add_assoc]

end Block
end EntropySecondOrder
