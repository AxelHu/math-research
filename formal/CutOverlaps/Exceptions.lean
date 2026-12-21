import CutOverlaps.Center

/-! Split the recentered error into the two common endpoint
averages, the complement of one typical set and a small residual
charge for each refinement. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps

variable {A : Type*} {s k n : ℕ} {U V D R G : Set (Path A)}
    {E : ℕ → Set (Path A)} {a : ℝ}

def residual (s : ℕ) (G : Set (Path A)) (E : ℕ → Set (Path A)) (i : ℕ) :=
  E i ∩ (shift ((i:ℤ)*s) ⁻¹' G)

theorem split_bit {X : Type*} (D B : Set X) (x : X) :
    bit D x ≤ bit (D \ B) x + bit B x := by
  by_cases d : x ∈ D <;> by_cases b : x ∈ B <;> simp [bit,d,b]

theorem split_ambiguity (s i : ℕ) (G : Set (Path A)) (E : ℕ → Set (Path A)) (x : Path A) :
    bit (moved s i (E i)) x ≤ bit Gᶜ x + bit (moved s i (residual s G E i)) x := by
  have z : shift (0:ℤ) x = x := by funext j; simp [shift]
  have e : x ∈ moved s i (residual s G E i) ↔ x ∈ moved s i (E i) ∧ x ∈ G := by
    simp only [moved,residual,mem_preimage,mem_inter_iff,shift_twice,neg_add_cancel,z]
  by_cases d : x ∈ moved s i (E i) <;> by_cases g : x ∈ G <;> simp [bit,e,d,g]

theorem split_rate (hk : 0 < k) (ha : 0 < a)
    (cover : D ⊆ U ∪ (shift (spanLength n s k) ⁻¹' V) ∪ R)
    (G : Set (Path A)) (E : ℕ → Set (Path A)) (x : Path A) :
    rate s k D E x ≤ common n s U V a x + bit Gᶜ x + rate s k R (residual s G E) x := by
  have c : D \ R ⊆ U ∪ (shift (spanLength n s k) ⁻¹' V) :=
    fun _ h => (cover h.1).resolve_right h.2
  have b := common_bound c ha x
  have m : 0 < (k:ℝ) := by positivity
  unfold rate
  apply (div_le_iff₀ m).mpr
  rw [add_mul,div_mul_cancel₀ _ m.ne']
  calc
    _ ≤ ∑ i ∈ Finset.range k,
        ((bit (D \ R) (shift (-((i:ℤ)*s)) x) + bit Gᶜ x) +
          (bit (moved s i R) x + bit (moved s i (residual s G E i)) x)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have y : bit (moved s i D) x ≤ bit (D \ R) (shift (-((i:ℤ)*s)) x) +
          bit (moved s i R) x := by
        simp only [moved,bit_preimage]
        exact split_bit D R _
      linarith only [y,split_ambiguity s i G E x]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
        Finset.card_range,nsmul_eq_mul]
      exact add_le_add ((add_le_add b le_rfl).trans_eq (by ring)) le_rfl

variable [MeasurableSpace A]

theorem residual_measurable (s : ℕ) (hG : MeasurableSet G)
    (hE : ∀ i < k, MeasurableSet (E i)) (i : ℕ) (hi : i < k) :
    MeasurableSet (residual s G E i) :=
  (hE i hi).inter (hG.preimage (measurable_shift _))

end CutOverlaps
