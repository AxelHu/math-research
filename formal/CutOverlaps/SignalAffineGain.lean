import CutOverlaps.SignalReading

/-! The information of the subsequent block with a fine grid
at its own starting point has an affine lower bound uniform
over all block lengths, even when some lengths remain bounded. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Chunk
open Cells Components

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] (p : Process A) (U : Cells (Path A))

theorem monotone : Monotone (gain p U) :=
  fun _ _ h => cmi_right p.law (((trivialCells A).snd _).trans (fun _ _ hit => shorter_prefix h hit))

theorem completed (m k : ℕ) (pos : 0 < m) (v : ℝ)
    (step : ∀ n < k*m, gain p U n + v ≤ gain p U (n+m)) :
    k*v ≤ gain p U (k*m) := by
  suffices ∀ i ≤ k, i*v ≤ gain p U (i*m) from this k le_rfl
  intro i
  induction i with
  | zero =>
    intro _
    rw [Nat.cast_zero,zero_mul]
    exact cmi_nonneg p.law _ _ _
  | succ i ih =>
    intro le
    rw [Nat.cast_succ,add_mul,one_mul,Nat.succ_mul]
    exact (add_le_add (ih (by omega)) le_rfl).trans
      (step _ (Nat.mul_lt_mul_of_pos_right le pos))

end CutOverlaps.Chunk

namespace CutOverlaps.Phase.Presentation
open Components Angles Cells

variable {A 𝕜 K : Type*} [MeasurableSpace A] [RCLike 𝕜]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    (s : Presentation r.inner K) [CompactSpace I] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype K]
    (d : Distortion.Data g Z) (live : Z.Nonempty) (sub : Z ⊆ I) (p : Process A)

include d live sub in
theorem affine_gain {a c : ℝ} (above : s.lyapunov p < a) (below : c < s.projectionEntropy p) :
    ∃ C : ℝ, ∀ n L : ℕ, n*a+C ≤ L →
      n*c-C ≤ Chunk.gain p (s.coding.cell 0 L) n := by
  by_cases neg : c ≤ 0
  · refine ⟨0,fun n L _ => ?_⟩
    rw [sub_zero]
    exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) neg).trans
      (cmi_nonneg _ _ _ _)
  have pos := (s.lyapunov_positive d live sub p).trans above
  obtain ⟨m,hm,price⟩ := ProfileArithmetic.chunk_size p below
  obtain ⟨C,all⟩ := s.chunk_increment d live sub p above m
  refine ⟨max C (m*c),?_⟩
  intro n L room
  let k := n/m
  have small : k*m ≤ n := Nat.div_mul_le_self n m
  have range : n ≤ k*m + m := by
    have a := Nat.mod_add_div n m
    rw [Nat.mul_comm m] at a
    have b := Nat.mod_lt n hm
    unfold k
    omega
  have lower : n*c-max C (m*c) ≤ k*(m*c) := by
    have q := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr range)
      (lt_of_not_ge neg).le
    push_cast at q
    linarith only [q,le_max_right C (m*c)]
  refine lower.trans ((Chunk.completed p _ m k hm _ ?_).trans (Chunk.monotone p _ small))
  intro j hj
  have good := (add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hj.le.trans small)) pos.le)
    (le_max_left C (m*c))).trans room
  exact (add_le_add le_rfl price).trans (all j L good)

end CutOverlaps.Phase.Presentation
