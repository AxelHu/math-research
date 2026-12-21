import CutOverlaps.ReturnGeometry

/-! Joint use of the common test set and the dyadic entropy
estimate. Geometry is required only for the finitely many strict
refinements and for actual targets of each such refinement. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.Ends

variable {A ι α β : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype α] [DecidableEq α]
    {p : Process A} {ν : ι → Measure (Future A)}
    {ε η : ℝ} (d : Ends p ν ε η) {n : ℕ} {B : ℕ → Type*}

def returnData (q : Tower A n B) (P : Cells (Path A)) (Z : ℕ → Cells (Path A))
    (a h K c : ℕ) (j : ℕ → ι) (i l : ℕ)
    (w : α → ℝ) (r : ℝ) (X : Path A → α) (V : Path A → β) :=
  let s := (K+1)*n
  Geometry n a h K s (2^i) l w r X V (d.keep n s (fun u => 2^u) (width c n) j i)
    (q.observe (i+1) ((l:ℤ)*s)) ((q.history i s (2^i) P l).pair (Z i))

variable [Nonempty A]

theorem tested_charge (hp : p.Positive) (hη : 0 < η) (hn : 0 < n)
    (q : Tower A n B) (P : Cells (Path A)) (Z : ℕ → Cells (Path A)) (m : ℕ)
    (terminal : q.reading m = P)
    (resolves : ∀ i, P.refines (q.reading (i+1)))
    {a h K c : ℕ} (na : n = a*h) (hk : 8 ≤ K) (hc : K+1 ≤ c)
    {G : Set (Path A)} (hG : MeasurableSet G) (j : ℕ → ι)
    {w : α → ℝ} {r ρ : ℝ} {X : Path A → α} {V : Path A → β}
    (hr : 0 ≤ ρ) (strong : rateEnough (Fintype.card A) h K ρ)
    (common : AllTests p.law (shift h) X V G w r ρ)
    (geometry : ∀ i ∈ q.active m, ∀ l < (2:ℕ)^i,
      Nonempty (d.returnData q P Z a h K c j i l w r X V))
    {C : ℝ} (hC : 0 ≤ C) {e : ℕ → ℝ} (he : Antitone e) (z : ∀ v, 0 ≤ e v)
    (tree : ∀ i ∈ q.active m, Cells.entropy
      (ProbabilityTheory.cond p.law (d.keep n ((K+1)*n) (fun u => 2^u) (width c n) j i))
      univ (Z i) (q.initial i ((K+1)*n) (2^i)) ≤ treeBound C e c n i) :
    Cells.outside p n P (q.reading 0) ≤ remoteBound C e c n +
      allowance (Fintype.card A) n (Real.sqrt η) (p.law.real Gᶜ) := by
  refine d.dyadic hp hη hn q P Z m terminal resolves (by omega : 0 < c)
    (le_mul_of_one_le_left (Nat.zero_le _) (Nat.succ_pos K))
    (Nat.mul_le_mul_right n hc) hG j ?_ hC he z tree
  intro i hi l hl
  obtain ⟨g⟩ := geometry i hi l hl
  exact Geometry.bound g p hl hk hn na hr strong common

end CutOverlaps.Ends
