import CutOverlaps.Histories
import CutOverlaps.ReportTotal
import CutOverlaps.Normalized

/-! Charge the final product partition once along the full list
of strict refinements. Here the reports and the ambiguity sets are
constructed directly from the arrangement of targets and guards. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.Ends

variable {A ι : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] {p : Process A} {ν : ι → Measure (Future A)}
    {ε η : ℝ} (e : Ends p ν ε η) {n : ℕ} {B : ℕ → Type*}

def ambiguousAt (q : Tower A n B) (P : Cells (Path A)) (Z : ℕ → Cells (Path A))
    (s : ℕ) (k N : ℕ → ℕ) (j : ℕ → ι) (i l : ℕ) :=
  Cells.ambiguous (e.keep n s k N j i) (q.observe (i+1) ((l:ℤ)*s))
    ((q.history i s (k i) P l).pair (Z i))

def treePrice (q : Tower A n B) (Z : ℕ → Cells (Path A)) (s : ℕ)
    (k N : ℕ → ℕ) (j : ℕ → ι) (i : ℕ) :=
  let D := e.keep n s k N j i
  p.law.real D * Cells.entropy (ProbabilityTheory.cond p.law D) univ
    (Z i) (q.initial i s (k i))

variable [Nonempty A]

theorem product_charge (hp : p.Positive) (hη : 0 < η) (q : Tower A n B)
    (P : Cells (Path A)) (Z : ℕ → Cells (Path A)) (m : ℕ)
    (terminal : q.reading m = P)
    (resolves : ∀ i, P.refines (q.reading (i+1)))
    {s : ℕ} (hs : n ≤ s) {G : Set (Path A)} (hG : MeasurableSet G)
    {N k : ℕ → ℕ} (scale : ∀ i ∈ q.active m, n+i ≤ N i)
    (len : ∀ i ∈ q.active m, spanLength n s (k i) ≤ N i)
    (hk : ∀ i, 0 < k i) (j : ℕ → ι)
    (amb : ∀ i ∈ q.active m, ∀ l < k i,
      p.law.real (e.ambiguousAt q P Z s k N j i l ∩ (shift ((l:ℤ)*s) ⁻¹' G)) ≤
        ambiguityBudget (Fintype.card A) n) :
    Cells.outside p n P (q.reading 0) ≤
      (∑ i ∈ q.active m, (1 + e.treePrice q Z s k N j i) / (k i:ℝ)) +
        allowance (Fintype.card A) n (Real.sqrt η) (p.law.real Gᶜ) := by
  have localP : ∀ x y, block 0 n y = block 0 n x → y ∈ P.atPoint x := by
    rw [←terminal]
    exact fun _ _ h => congrArg (q.label m) h
  let R := fun i => q.plan i s (k i) P (Z i) hs localP (resolves i)
  have h := e.report_total hp hη q m hG scale len hk j R amb
  rw [terminal] at h
  refine h.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have price : (R i).price p (e.keep n s k N j i) = e.treePrice q Z s k N j i := by
    change Cells.entropy p.law (e.keep n s k N j i) (Z i) (q.history i s (k i) P 0) = _
    rw [q.history_zero,Cells.normalized_entropy p.law (e.keep_measurable _ _ _ _ _ _)]
    rfl
  rw [price]

end CutOverlaps.Ends
