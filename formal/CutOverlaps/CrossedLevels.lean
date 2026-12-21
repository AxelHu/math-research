import CutOverlaps.FrequentCuts

/-! Levels that share one stopping position. The upper bound
only uses the bound on a single relative drop. The scale sequence
need not be monotone. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Continuations
open TestGeometry Phase

variable {φ : ℕ → ℝ} {D b j : ℕ} {β : ℝ}

def Drop (φ : ℕ → ℝ) (D : ℕ) :=
  ∀ j : ℕ, φ j ≤ (2:ℝ)^D * φ (j+1)

def Cross (φ : ℕ → ℝ) (β : ℝ) (j u : ℕ) :=
  φ (j+1) ≤ β*period u ∧ β*period u < φ j

def levels (φ : ℕ → ℝ) (β : ℝ) (j : ℕ) (U : Finset ℕ) :=
  U.filter (Cross φ β j)

theorem near {u v : ℕ} (slow : Drop φ D) (pos : 0 ≤ β)
    (a : Cross φ β j u) (b : Cross φ β j v) : v < u+D := by
  by_contra! h
  have l : D ≤ v := by omega
  have gap : (2:ℝ)^D * (β * period v) ≤ β * period u := by
    rw [mul_left_comm,expand_period l]
    exact mul_le_mul_of_nonneg_left (mesh_mono (by omega)) pos
  exact a.2.not_ge ((slow j).trans ((mul_le_mul_of_nonneg_left b.1
    (by positivity : 0 ≤ (2:ℝ)^D)).trans gap))

theorem multiplicity (slow : Drop φ D) (pos : 0 ≤ β) (j : ℕ) (U : Finset ℕ) :
    (levels φ β j U).card ≤ D := by
  let V := levels φ β j U
  by_cases h : V.Nonempty
  · let u := V.min' h
    have hu : u ∈ V := V.min'_mem h
    have all : V ⊆ Finset.Ico u (u+D) := by
      intro v hv
      exact Finset.mem_Ico.mpr ⟨V.min'_le v hv,
        near slow pos (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2⟩
    have q := Finset.card_le_card all
    rwa [Nat.card_Ico,Nat.add_sub_cancel_left] at q
  change V.card ≤ D
  rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty]
  exact Nat.zero_le _

variable {A : Type*} [MeasurableSpace A] (p : Process A) (a : ℕ) (κ : ℝ)

def wasted (b : ℕ) (φ : ℕ → ℝ) (β : ℝ) (U : Finset ℕ) (x : Path A) : ℝ :=
  ∑ j ∈ Finset.range b,
    if p.good a κ (block 0 (j+1) x) then 0 else ((levels φ β j U).card:ℝ)

theorem waste_nonnegative (b : ℕ) (φ : ℕ → ℝ) (β : ℝ) (U : Finset ℕ) (x : Path A) :
    0 ≤ wasted p a κ b φ β U x := by
  apply Finset.sum_nonneg
  intro j _
  split <;> positivity

end CutOverlaps.Continuations
