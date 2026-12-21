import CutOverlaps.ProductCharge
import CutOverlaps.Schedule

/-! Dyadic charge from the two explicit geometric estimates.
The upper estimate in this statement is for the ordinary
conditional entropy of the normalized restriction. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps

variable {A ι : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {p : Process A} {ν : ι → Measure (Future A)}
    {ε η : ℝ} (d : Ends p ν ε η) {n : ℕ} {B : ℕ → Type*}

theorem Ends.dyadic (hp : p.Positive) (hη : 0 < η) (hn : 0 < n)
    (q : Tower A n B) (P : Cells (Path A)) (Z : ℕ → Cells (Path A)) (m : ℕ)
    (terminal : q.reading m = P)
    (resolves : ∀ i, P.refines (q.reading (i+1)))
    {c s : ℕ} (hc : 0 < c) (hs : n ≤ s) (hs' : s ≤ c*n)
    {G : Set (Path A)} (hG : MeasurableSet G) (j : ℕ → ι)
    (amb : ∀ i ∈ q.active m, ∀ l < (2:ℕ)^i,
      p.law.real (d.ambiguousAt q P Z s (fun r => 2^r) (width c n) j i l ∩
        (shift ((l:ℤ)*s) ⁻¹' G)) ≤ ambiguityBudget (Fintype.card A) n)
    {C : ℝ} (hC : 0 ≤ C) {e : ℕ → ℝ} (he : Antitone e) (z : ∀ v, 0 ≤ e v)
    (tree : ∀ i ∈ q.active m, Cells.entropy
      (ProbabilityTheory.cond p.law (d.keep n s (fun r => 2^r) (width c n) j i))
      univ (Z i) (q.initial i s (2^i)) ≤ treeBound C e c n i) :
    Cells.outside p n P (q.reading 0) ≤ remoteBound C e c n +
      allowance (Fintype.card A) n (Real.sqrt η) (p.law.real Gᶜ) := by
  have a := d.product_charge hp hη q P Z m terminal resolves hs hG
    (N := width c n) (k := fun i => 2^i) (fun i _ => dyadic_schedule hn hc i)
    (fun i _ => schedule_length hs hs' i) (fun _ => by positivity) j amb
  refine a.trans (add_le_add (sum_price hC he z hc hn ?_) le_rfl)
  intro i hi
  let D := d.keep n s (fun r => 2^r) (width c n) j i
  have u : p.law.real D ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  exact (mul_le_mul_of_nonneg_left (tree i hi) measureReal_nonneg).trans
    (mul_le_of_le_one_left (treeBound_nonneg hC he c n i) u)

end CutOverlaps
