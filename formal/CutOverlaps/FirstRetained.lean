import CutOverlaps.FirstTrial

/-! From the geometric tests to the sublinear price under
the retained law. The constant is independent of the exponent
of the terminal reading. The error is taken from the original
grid before the four levels are changed. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.First
open Cells Components Grid Phase

universe uX

variable {A ι I X : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype I] [MetricSpace X] [CompactSpace X] {f : A → Action X}
    {p : Process A} {ν : ι → Measure (Future A)} [∀ j, IsProbabilityMeasure (ν j)]
    {ε η C K β θ : ℝ} {n B D : ℕ} {e : Ends p ν ε η}
    {F V : Cells (Path A)} {s : Presentation f I}

def expense (K β R : ℝ) (w : ℕ) := Grid.constant (max (max (Grid.allowance K w) (24/β)) (4*R))

theorem Trial.retained (t : Trial.{uX,_,_,_,_} s θ e n F V C β)
    (a : Schedule n B t.q) (fits : Fits a D K)
    (d : s.coding.Distortion D) (good : s.coding.Good p.law θ)
    (accurate : Accurate f n F (period (B*n+1))) (le : C ≤ K)
    (large : 2*Fintype.card I ≤ K) (size : 48 ≤ β*(1+2*(n:ℝ)))
    (word : (words A n).refines F) (product : (productLabel f n).refines V) :
    ∃ j, entropy (ProbabilityTheory.cond p.law (e.rejected j n n)ᶜ) univ V F ≤
      expense K β e.D (count I) *
        (1 + (n:ℝ)*((s.coding.scales θ).profile p 0 le_rfl).e n) := by
  have hK : 0 ≤ K := le_trans (by positivity : 0 ≤ 2*(Fintype.card I:ℝ)) large
  have hw := count_pos I
  have hc := hK.trans (allowance_length hw K)
  have hk : 0 ≤ max (max (Grid.allowance K (count I)) (24/β)) (4*e.D) :=
    hc.trans ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨z⟩ := (t.stationary a fits d good accurate le large).plot hK hw
  let u := z.trial.trial word size
  refine ⟨u.j,(u.witness.certificate.charge hk (drop_nonneg _ n) word product).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (a.drop_bound (s.coding.scales θ) p hc) (Nat.cast_nonneg _))) (constant_nonneg hk)

end CutOverlaps.First
