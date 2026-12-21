import CutOverlaps.Applied
import CutOverlaps.StrictSum

/-! Total entropy inequality for the actual reports. This theorem
leaves two geometric inputs visible: the ambiguity probabilities
and the entropy of the remote tree reports on the retained words. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.Ends

variable {A ι : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] {p : Process A} {ν : ι → Measure (Future A)}
    {ε η : ℝ} (e : Ends p ν ε η)

def keep (n s : ℕ) (k N : ℕ → ℕ) (j : ℕ → ι) (r : ℕ) :=
  (e.rejected (j r) (spanLength n s (k r)) (N r))ᶜ

theorem keep_measurable (n s : ℕ) (k N : ℕ → ℕ) (j : ℕ → ι) (r : ℕ) :
    MeasurableSet (e.keep n s k N j r) := (e.rejected_measurable _ _ _).compl

variable [Nonempty A]

theorem report_total (hp : p.Positive) (hη : 0 < η)
    {n s : ℕ} {B : ℕ → Type*} (q : Tower A n B) (m : ℕ)
    {G : Set (Path A)} (hG : MeasurableSet G)
    {N k : ℕ → ℕ} (scale : ∀ i ∈ q.active m, n+i ≤ N i)
    (len : ∀ i ∈ q.active m, spanLength n s (k i) ≤ N i)
    (hk : ∀ i, 0 < k i) (j : ℕ → ι)
    (R : ∀ i, q.Reports i s (k i))
    (amb : ∀ i ∈ q.active m, ∀ l < k i,
      p.law.real ((R i).ambiguity (e.keep n s k N j i) l ∩ (shift ((l:ℤ)*s) ⁻¹' G)) ≤
        ambiguityBudget (Fintype.card A) n) :
    Cells.outside p n (q.reading m) (q.reading 0) ≤
      (∑ i ∈ q.active m, (1 + (R i).price p (e.keep n s k N j i)) / (k i:ℝ)) +
        allowance (Fintype.card A) n (Real.sqrt η) (p.law.real Gᶜ) := by
  let E := fun i => (R i).ambiguity (e.keep n s k N j i)
  have U := e.charging hp hη q (q.active m) (q.active_strict m) hG scale len hk j E
    (fun i l _ => (R i).measurable _ l) amb
  rw [←q.strict_sum p m]
  refine le_trans ?_ (add_le_add le_rfl U)
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have t := (R i).charge_bound p hp (hk i) (e.keep_measurable n s k N j i)
  simpa only [E,keep,compl_compl] using t

end CutOverlaps.Ends
