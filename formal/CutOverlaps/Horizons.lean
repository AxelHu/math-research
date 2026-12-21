import CutOverlaps.AlarmPrice

/-!
# Revealing a finite string of initially hidden centers

At time i there are n−i hidden centers. The compatible histories
are recorded at the origin before applying the shift.
-/

noncomputable section
open MeasureTheory MeasurableSpace Finset
namespace CutOverlaps

variable {Ω α β : Type*} {m e m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → α} {V : Ω → β} {T : Ω → Ω}
    {M : ℕ → MeasurableSpace Ω} {F : ℕ → Ω → ℝ}

structure Horizons (m e m₀ : MeasurableSpace Ω) (T : Ω → Ω)
    (X : Ω → α) (V : Ω → β) (M : ℕ → MeasurableSpace Ω) : Prop extends
    View m e m₀ T X V where
  contains : ∀ j, m ≤ M j
  inside : ∀ j, M j ≤ e
  down : Antitone M
  follow : ∀ j, M (j+1) ≤ MeasurableSpace.comap T (M j)

abbrev revealAt (m₀ : MeasurableSpace Ω) (M : ℕ → MeasurableSpace Ω) (T : Ω → Ω)
    (n i : ℕ) : MeasurableSpace Ω :=
  if i < n then observed (M (n-i-1)) T i else m₀

def payAt (F : ℕ → Ω → ℝ) (T : Ω → Ω) (n i : ℕ) : Ω → ℝ :=
  F (n-i-1) ∘ T^[i]

lemma Horizons.sub (h : Horizons m e m₀ T X V M) (i : ℕ) : M i ≤ m₀ :=
  (h.inside i).trans h.full

lemma Horizons.initial (h : Horizons m e m₀ T X V M) (n : ℕ) :
    M (n-1) ≤ revealAt m₀ M T n 0 := by
  unfold revealAt
  split
  · rw [Nat.sub_zero]
    exact le_of_eq MeasurableSpace.comap_id.symm
  · exact h.sub _

lemma Horizons.record (h : Horizons m e m₀ T X V M) (mt : Measurable T)
    (mf : ∀ j, Measurable[M j] (F j)) (nn : ∀ j x, 0 ≤ F j x) (n : ℕ) :
    Record (revealAt m₀ M T n) (fun i => X ∘ T^[i]) (payAt F T n) m₀ := by
  have full (i : ℕ) : revealAt m₀ M T n i ≤ m₀ := by
    unfold revealAt
    split
    · exact (comap_mono (h.sub _)).trans (measurable_iff_comap_le.mp (mt.iterate i))
    · exact le_rfl
  refine ⟨monotone_nat_of_le_succ ?_,full,?_,?_,fun _ _ => nn _ _⟩
  · intro i
    by_cases more : i+1 < n
    · have hi : i < n := by omega
      rw [revealAt,if_pos hi,revealAt,if_pos more,
        show n-i-1 = n-(i+1)-1+1 by omega]
      simpa only [observed,Function.iterate_succ',comap_comp] using
        comap_mono (g := T^[i]) (h.follow (n-(i+1)-1))
    · rw [show revealAt m₀ M T n (i+1) = m₀ by simp [revealAt,more]]
      exact full i
  · intro i a
    by_cases hn : i+1 < n
    · rw [revealAt,if_pos hn,observed,Function.iterate_succ',← comap_comp]
      exact ⟨_,(comap_mono (h.contains _)) _ (h.reveal a),rfl⟩
    · rw [revealAt,if_neg hn]
      exact (h.symbol mt a).preimage (mt.iterate i)
  · intro i
    by_cases hn : i < n
    · rw [revealAt,if_pos hn]
      exact (mf _).comp (Measurable.of_comap_le le_rfl)
    · rw [revealAt,if_neg hn]
      exact ((mf _).mono (h.sub _) le_rfl).comp (mt.iterate i)

variable [Fintype α] [DecidableEq α] [Fintype β] {q : α → ℝ} {r : ℝ}

def Challenge (α : Type*) [Fintype α] [DecidableEq α] (q : α → ℝ) (r : ℝ) (n : ℕ) :=
  {p : Finset (Fin n → α) × Finset (Fin n) //
    Tested p.1 p.2 q r ∧ 3*n ≤ 4*p.2.card}

instance (n : ℕ) : Fintype (Challenge α q r n) := by
  classical
  unfold Challenge
  infer_instance

def OutsideTests (μ : Measure Ω) (T : Ω → Ω) (X : Ω → α)
    (M : ℕ → MeasurableSpace Ω) (G : Set Ω) (q : α → ℝ) (r c : ℝ) : Prop :=
  ∀ (n : ℕ) (D : Ω → Challenge α q r n),
    (∀ v, MeasurableSet[M (n-1)] {x | D x = v}) →
    ∀ W : Set Ω, MeasurableSet[M (n-1)] W →
      μ.real (W ∩ {x | window T X n x ∈ (D x).val.1} ∩ G) ≤ μ.real W * Real.exp (-(n*c))

end CutOverlaps
