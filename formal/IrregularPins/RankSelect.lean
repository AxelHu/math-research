import IrregularPins.RankMin

/-! Pigeonhole selection uses one law and the same histories at all proposed lengths. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins.Persist


variable {Ω I V : Type*} [Fintype Ω] {d J L : ℕ}
  (A : Tubes Ω V d) (Q : Law Ω) (f : ℕ → Ω → I)

def posterior (j : ℕ) (x : Ω) := Q.fibre (f j) (f j x)

def rank (i j : ℕ) (x : Ω) := A.low (posterior Q f j x) i j
def raised (i j : ℕ) (x : Ω) := A.high (posterior Q f j x) i j
def unequal (i j : ℕ) (x : Ω) := rank A Q f i j x ≠ raised A Q f i j x

theorem rank_le (i j : ℕ) (x : Ω) : rank A Q f i j x ≤ d := A.cap _

theorem interlace (i j : ℕ) (x : Ω) :
    rank A Q f i j x ≤ raised A Q f i j x ∧ raised A Q f i j x ≤ rank A Q f (i+1) j x :=
  A.interlace _ i j

theorem count_changes (j L : ℕ) (x : Ω) :
    SpreadProjections.count (range L) (fun i => unequal A Q f i j x) ≤ d := by
  have he (i) (_ : i ∈ range L) :
      mark (unequal A Q f i j x) ≤ (rank A Q f (i+1) j x:ℝ) - rank A Q f i j x := by
    obtain ⟨h₁,h₂⟩ := interlace A Q f i j x
    rw [mark,unequal]
    split
    · rw [le_sub_iff_add_le]
      exact_mod_cast (show 1 + rank A Q f i j x ≤ rank A Q f (i+1) j x by omega)
    · exact sub_nonneg.mpr (by exact_mod_cast h₁.trans h₂)
  have hh := sum_le_sum he
  rw [sum_range_sub (fun i => (rank A Q f i j x:ℝ))] at hh
  exact hh.trans ((sub_le_self _ (Nat.cast_nonneg _)).trans (by exact_mod_cast rank_le A Q f _ _ _))

theorem select {u : ℝ} (hl : 0 < L) (hu : (J:ℝ)*d ≤ L*u) :
    ∃ i < L, Q.tally J (unequal A Q f i) ≤ u := by
  have h (j) (_ : j ∈ range J) :
      (∑ i ∈ range L, Q.mass (unequal A Q f i j)) ≤ d := by
    rw [←Q.ev_count _ (fun i => unequal A Q f i j),←Q.ev_const (d:ℝ)]
    exact Q.ev_mono fun x _ => count_changes A Q f j L x
  have ht := sum_le_sum h
  rw [sum_const,card_range,nsmul_eq_mul,sum_comm] at ht
  by_contra! hf
  have hw := sum_lt_sum_of_nonempty (show (range L).Nonempty from ⟨0,mem_range.mpr hl⟩)
    (fun i hi => hf i (mem_range.mp hi))
  rw [sum_const,card_range,nsmul_eq_mul] at hw
  exact hw.not_ge (ht.trans hu)

end IrregularPins.Persist
