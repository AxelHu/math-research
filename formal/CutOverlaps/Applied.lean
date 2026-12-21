import CutOverlaps.TreeTotal
import CutOverlaps.TwoEnds

/-! An actual choice of the good-word event of the tree estimate.
The selector keeps precisely the words that pass the density test
and the point-mass test. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.Ends

variable {A ι : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] {p : Process A} {ν : ι → Measure (Future A)}
    {ε η : ℝ} (e : Ends p ν ε η)

def rejected (j : ι) (b N : ℕ) : Set (Path A) :=
  (block 0 b ⁻¹' discarded p (ν j) e.D ε b) ∪ light p b (wordFloor (Fintype.card A) N)

theorem rejected_measurable (j : ι) (b N : ℕ) :
    MeasurableSet (e.rejected j b N) :=
  (prefix_measurable (fun w : Word A b => w ∈ discarded p (ν j) e.D ε b)).union
    (light_measurable _ _ _)

omit [MeasurableSingletonClass A] in
theorem rejected_cover (j : ι) (b N : ℕ) :
    e.rejected j b N ⊆ e.minus ∪ (shift b ⁻¹' e.plus) ∪
      light p b (wordFloor (Fintype.card A) N) :=
  union_subset_union (e.cover b j) Subset.rfl

omit [MeasurableSingletonClass A] in
theorem retained (j : ι) (b N : ℕ) {x : Path A} (h : x ∉ e.rejected j b N) :
    conditionalTail p (ν j) e.D (block 0 b x) ≤ ε ∧
      wordFloor (Fintype.card A) N ≤ wordProb p (block 0 b x) :=
  ⟨e.good j _ (fun a => h (Or.inl a)),le_of_not_gt fun a => h (Or.inr a)⟩

def level (j : ι) (n s k N : ℕ) (hk : 0 < k)
    (E : ℕ → Set (Path A)) (hm : ∀ i < k, MeasurableSet (E i)) : Level A where
  k := k
  pos := hk
  discard := e.rejected j (spanLength n s k) N
  ambiguous := E
  rare := light p (spanLength n s k) (wordFloor (Fintype.card A) N)
  md := e.rejected_measurable _ _ _
  me := hm
  mr := light_measurable _ _ _

variable [Nonempty A]

theorem rejected_mass (j : ι) {b N : ℕ} (len : b ≤ N) :
    p.law.real (e.rejected j b N) ≤ 2*η + (1/4:ℝ)^N := by
  refine (measureReal_mono (e.rejected_cover j b N)).trans ?_
  refine (measureReal_union_le _ _).trans (add_le_add ?_ (light_decay p len))
  refine (measureReal_union_le _ _).trans ?_
  rw [p.shift_measure e.mplus,two_mul]
  exact add_le_add e.small_minus e.small_plus

theorem charging (hp : p.Positive) (hη : 0 < η)
    {n s : ℕ} {B : ℕ → Type*} (q : Tower A n B)
    (t : Finset ℕ) (strict : ∀ i ∈ t, q.splits i)
    {G : Set (Path A)} (hG : MeasurableSet G)
    {N k : ℕ → ℕ} (scale : ∀ i ∈ t, n+i ≤ N i)
    (len : ∀ i ∈ t, spanLength n s (k i) ≤ N i)
    (hk : ∀ i, 0 < k i) (j : ℕ → ι)
    (E : ℕ → ℕ → Set (Path A)) (hm : ∀ i, ∀ l < k i, MeasurableSet (E i l))
    (amb : ∀ i ∈ t, ∀ l < k i,
      p.law.real (E i l ∩ (shift ((l:ℤ)*s) ⁻¹' G)) ≤ ambiguityBudget (Fintype.card A) n) :
    (∑ i ∈ t, charge p s (k i) (e.rejected (j i) (spanLength n s (k i)) (N i))
        (E i) (q.increment p i)) ≤
      allowance (Fintype.card A) n (Real.sqrt η) (p.law.real Gᶜ) := by
  have m : p.law.real e.minus ≤ (Real.sqrt η)^2 := by
    rw [Real.sq_sqrt hη.le]
    exact e.small_minus
  have l : p.law.real e.plus ≤ (Real.sqrt η)^2 := by
    rw [Real.sq_sqrt hη.le]
    exact e.small_plus
  let r := fun i => e.level (j i) n s (k i) (N i) (hk i) (E i) (hm i)
  exact tree_total p hp (s := s) q t strict (Real.sqrt_pos.mpr hη) e.mminus e.mplus
    hG m l scale r len (fun i _ => e.rejected_cover (j i) _ _) (fun _ _ => Subset.rfl) amb

end CutOverlaps.Ends
