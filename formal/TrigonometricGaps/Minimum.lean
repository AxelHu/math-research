import TrigonometricGaps.Replace
import TrigonometricGaps.Weights
import TrigonometricGaps.AngularGrid

/-!
The shortest interval supporting a prescribed number of Fourier zeros.
All frequencies in this file are positive integers at most N. We allow
arbitrary probability measures, without symmetry or support assumptions
beyond the stated interval.
-/

noncomputable section
open Set Real MeasureTheory

namespace TrigonometricGaps

def spectrum (A : Finset ℕ) (i : A) : ℝ := i.val

theorem range_spectrum (A : Finset ℕ) : range (spectrum A) = Grid.frequencies A := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.val,i.property,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi⟩,rfl⟩

variable {N k : ℕ} {A : Finset ℕ}

theorem spectrum_pos (ha : A ⊆ Finset.Ioc 0 N) (i : A) : 0 < spectrum A i :=
  Nat.cast_pos.mpr (Finset.mem_Ioc.mp (ha i.property)).1

theorem final_block (h : k < N) :
    Dual.M (spectrum (Finset.Ioc k N)) = Grid.radius N k / π ∧
    ∀ c : ℝ, ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧
      μ.support ⊆ Icc (c - Grid.radius N k / π / 2) (c + Grid.radius N k / π / 2) ∧
      ∀ i, Dual.fourier μ (spectrum (Finset.Ioc k N) i) = 0 := by
  obtain ⟨Q,hQ,_,hz⟩ := Grid.terminal_seed h
  exact Angular.terminal_eq_and_unique h
    ((range_spectrum _).trans (Grid.frequencies_block N k)) ⟨Q,hQ,hz⟩
    (Grid.weights_exist_unique h)

/-- The normalized products of cosines give the actual probability at any
fixed interval centre. -/
theorem final_probability (h : k < N) (c : ℝ) :
    ∀ μ : Measure ℝ, (IsProbabilityMeasure μ ∧
      μ.support ⊆ Icc (c - Grid.radius N k / π / 2) (c + Grid.radius N k / π / 2) ∧
      ∀ i, Dual.fourier μ (spectrum (Finset.Ioc k N) i) = 0) ↔
        μ = Angular.atomic N k c (Grid.weights N k) := by
  have hw := Grid.weights_valid h
  have hsol := (Angular.valid_iff_atomic_dual
    ((range_spectrum _).trans (Grid.frequencies_block N k)) hw.1 c).mp hw
  intro μ
  exact ⟨fun hm => ((final_block h).2 c).unique hm hsol, fun he => he.symm ▸ hsol⟩

theorem nonterminal_strict (h : k < N) (ha : A ⊆ Finset.Ioc 0 N)
    (hc : A.card = N-k) (hne : A ≠ Finset.Ioc k N) :
    Grid.radius N k / π < Dual.M (spectrum A) := by
  letI := (Finset.card_pos.mp (show 0 < A.card by omega)).to_subtype
  obtain ⟨Q, hQ, hp⟩ := Grid.strict_witness h ha hc hne
  exact Angular.lt_M_of_strict_band (spectrum_pos ha) (Grid.radius_pos h)
    ((range_spectrum A).symm ▸ hQ) hp

theorem radius_card (ha : A ⊆ Finset.Ioc 0 N) :
    Grid.radius N (N-A.card) / π = (A.card : ℝ) / (2*(N : ℝ) - A.card + 1) := by
  have hle : A.card ≤ N := by simpa using Finset.card_le_card ha
  have he : N - (N - A.card) = A.card := by omega
  have hb : 0 < 2*(N : ℝ) - A.card + 1 := by
    have h' : (A.card : ℝ) ≤ N := by exact_mod_cast hle
    linarith [Nat.cast_nonneg (α := ℝ) N]
  unfold Grid.radius Grid.len
  rw [he]
  push_cast [Nat.cast_sub hle]
  rw [show (N : ℝ) + (N - (A.card : ℝ)) + 1 = 2*(N : ℝ) - A.card + 1 by ring]
  field_simp

/-- Section 6. Among all nonempty sets of a fixed size, the terminal block
alone minimizes M. -/
theorem minimum (ha : A ⊆ Finset.Ioc 0 N) (hne : A.Nonempty) :
    (A.card : ℝ) / (2*(N : ℝ) - A.card + 1) ≤ Dual.M (spectrum A) ∧
    (Dual.M (spectrum A) = (A.card : ℝ) / (2*(N : ℝ) - A.card + 1) ↔
      A = Finset.Ioc (N-A.card) N) := by
  have hle : A.card ≤ N := by simpa using Finset.card_le_card ha
  have hp := Finset.card_pos.mpr hne
  let k := N - A.card
  have hk : k < N := by unfold k; omega
  have hcard : A.card = N - k := by unfold k; omega
  rw [← radius_card ha]
  by_cases h : A = Finset.Ioc k N
  · have he : Dual.M (spectrum A) = Grid.radius N k / π :=
      (congrArg (fun B => Dual.M (spectrum B)) h).trans (final_block hk).1
    exact ⟨he.ge, fun _ => h, fun _ => he⟩
  · have hu := nonterminal_strict hk ha hcard h
    exact ⟨hu.le, fun e => False.elim (hu.ne' e), fun e => False.elim (h e)⟩

/-- A fixed positive tolerance already forces the block for the given N
and k. No uniformity in those two parameters is assumed. -/
theorem forced_block (h : k < N) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : Finset ℕ, A ⊆ Finset.Ioc 0 N → A.card = N-k →
      Dual.M (spectrum A) ≤ Grid.radius N k / π + δ → A = Finset.Ioc k N := by
  classical
  let F := ((Finset.Ioc 0 N).powerset).filter
    (fun A => A.card = N-k ∧ A ≠ Finset.Ioc k N)
  let gap := fun A => Dual.M (spectrum A) - Grid.radius N k / π
  by_cases hn : F.Nonempty
  · obtain ⟨B,hB,hmin⟩ := Finset.exists_min_image F gap hn
    obtain ⟨hb,hc,he⟩ := Finset.mem_filter.mp hB
    have hp : 0 < gap B :=
      sub_pos.mpr (nonterminal_strict h (Finset.mem_powerset.mp hb) hc he)
    refine ⟨gap B / 2, by positivity, ?_⟩
    intro A ha hc hu
    by_contra hne
    have hle := hmin A (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ha,hc,hne⟩)
    have hA : gap A ≤ gap B / 2 := sub_le_iff_le_add'.mpr hu
    linarith
  · refine ⟨1, one_pos, ?_⟩
    intro A ha hc _
    by_contra hne
    exact hn ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ha,hc,hne⟩⟩

end TrigonometricGaps
