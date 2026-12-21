import CutOverlaps.SignalBudget

/-! A linear observation protocol for spelling reports. The
number of sites is fixed after the target exponent and the
initial entropy allowance. All choices at a fixed length can
vary with that length. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Signal
open Components Grid Phase

variable {A M : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Monoid M] [MetricSpace M]
    {f : A → M} {p : Process A} {L n m : ℕ} {S a β z : ℝ}

def Schedule (f : A → M) (p : Process A) (L n m : ℕ) (S a β z : ℝ) : Prop :=
  ∃ (q : Copies p.law (words A n) (Fin m)) (O : Fin m → Cells (Path A))
      (R : Cells (Path A)) (s : ℝ),
    (words A n).refines R ∧ 0 ≤ s ∧ s ≤ 1 ∧ Accurate f n R s ∧
    entropyOf p R ≤ S*n ∧
    (∑ i, Cells.cmi (q.site i) (words A n) (O i) R) ≤ z*n ∧
    q.Stages O R (multiply f n) s (period (L*n)) (tolerance (a*n)) β (tolerance (a*n))

def Protocol (f : A → M) (p : Process A) (S : ℝ) : Prop :=
  ∀ L : ℕ, 0 < L → ∀ η : ℝ, 0 < η →
    ∃ (m : ℕ) (a β : ℝ) (err : ℕ → ℝ), 0 < a ∧ 0 < β ∧ Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, Schedule f p L n m (S+η) a β (err n)

variable [Nonempty A]

theorem scheduled {δ ε : ℝ} {k : ℕ}
    (table : Schedule f p L n m S a β z)
    (ha : 0 < a) (hb : 0 < β) (pt : 0 < δ*n)
    (endAt : ∀ s : ℝ, s ≤ 1 → s * tolerance (a*n)^k ≤ period (L*n))
    (low : tolerance (a*n) ≤ tolerance (δ*n)/2)
    (budget : ∀ I : ℝ, I ≤ z*n →
      k*(δ*n+2+((1+I)/(β^m*(δ*n)))*(n*symbolBits (Fintype.card A))) ≤ ε*n) :
    ∃ P : Cells (Path A), Accurate f n P (period (L*n)) ∧ entropyOf p P ≤ (S+ε)*n := by
  obtain ⟨q,O,R,s,h,nn,upper,initial,charge,info,test⟩ := table
  have known : Knows (words A n) (multiply f n) :=
    fun _ _ hy => multiply_depends f n hy
  have level : Resolves R (multiply f n) s := fun x y hy => initial y x hy
  have short : tolerance (a*n) ≤ 1 :=
    (tolerance_anti (show 0 ≤ a*n by positivity)).trans_eq (by simp [tolerance])
  obtain ⟨P,_,finer,precise,cost⟩ := q.report h known level test nn
    (period_pos _).le (tolerance_pos _) short pt hb Fintype.card_pos
    (First.spellings (show (words A n).refines (words A n) from fun _ => Subset.rfl) R)
    low k (endAt s upper)
  rw [Fintype.card_fin,First.bit_count] at cost
  refine ⟨P,fun x y hy => precise y x hy,?_⟩
  rw [PairReader.diff p finer,add_mul]
  exact add_le_add charge (cost.trans (budget _ info))

end CutOverlaps.Signal
