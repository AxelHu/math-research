import CutOverlaps.HistoryTailWindow

/-! Power estimate for the first separated word. The point after the
word may depend arbitrarily on its whole spelling. This also gives
the estimate for a deterministic zero at the right endpoint. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

variable {s : ℕ} {T R : Test G}

theorem icc_narrow (x : ℝ) (v : ℕ) :
    Narrow {z : unitInterval | (z:ℝ) ∈ Icc x (x+period v)} v := by
  intro y hy z hz
  rw [Subtype.dist_eq,Real.dist_eq]
  change |(y:ℝ)-z| ≤ period v
  exact abs_sub_le_iff.mpr ⟨by linarith only [hy.2,hz.1],by linarith only [hz.2,hy.1]⟩

theorem slice_count {v : ℕ} (hn : 0 < n) (large : 2*n ≤ v) (high : v ≤ k*n) :
    ∃ l : ℕ, l ≤ k ∧ l*n+n ≤ v ∧ v ≤ l*n+2*n := by
  have lo := (Nat.le_div_iff_mul_le hn).mpr large
  have hi := (Nat.div_le_div_right high).trans (Nat.mul_div_cancel k hn).le
  have up := Nat.div_mul_le_self v n
  have rem := Nat.mod_add_div v n
  have small := Nat.mod_lt v hn
  rw [mul_comm n] at rem
  refine ⟨v/n-1,by omega,?_⟩
  rw [Nat.sub_mul,one_mul]
  have wide : 2*n ≤ v/n*n := Nat.mul_le_mul_right _ lo
  omega

theorem Tape.power {v : ℕ} {P : Piece G} {S : Set unitInterval} {g : Piece G → ℝ}
    (h : Tape D n (a*n) k c T) (narrow : Narrow S v) (cap : ∀ U, g U ≤ 1)
    (miss : ∀ U, ¬ hits U S → g U ≤ 0) (hn : 0 < n)
    (pos : 0 ≤ a) (small : a ≤ 1) (high : v ≤ k*n)
    (room : charge D P + c < n) :
    T (fun V => g (P.join V)) ≤ tolerance (a*v-2*n) := by
  by_cases large : 2*n ≤ v
  · obtain ⟨l,hl,lo,up⟩ := slice_count hn large high
    have lo' : (l:ℝ)*n+n ≤ v := by exact_mod_cast lo
    have up' : (v:ℝ) ≤ l*n+2*n := by exact_mod_cast up
    refine (h.window P narrow cap miss hl (by linarith only [lo',room])).trans
      (tolerance_anti ?_)
    linarith only [mul_le_mul_of_nonneg_left up' pos,
      mul_le_mul_of_nonneg_right small (Nat.cast_nonneg n)]
  have top : (v:ℝ) ≤ 2*n := by exact_mod_cast (lt_of_not_ge large).le
  have nn : a*v-2*n ≤ 0 := sub_nonpos.mpr
    ((mul_le_of_le_one_left (Nat.cast_nonneg _) small).trans top)
  exact (h.le (fun _ => cap _)).trans (by simpa [tolerance] using tolerance_anti nn)

namespace Draw

theorem transfer (p : Draw G) (z : p.A → unitInterval) (S : Set unitInterval)
    {b : ℝ} (bound : p.avg (fun U => if hits U S then 1 else 0) ≤ b) :
    p.ν.real {i | (p.piece i).act (z i) ∈ S} ≤ b := by
  let E := {i | (p.piece i).act (z i) ∈ S}
  have me : MeasurableSet E := (Set.toFinite E).measurableSet
  have id : p.ν.real E = ∫ i, E.indicator (fun _ => (1:ℝ)) i ∂p.ν := by
    rw [integral_indicator me,setIntegral_const,smul_eq_mul,mul_one]
  rw [id,integral_fintype Integrable.of_finite]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) bound
  rw [smul_eq_mul,p.weight]
  apply mul_le_mul_of_nonneg_left _ (p.positive i).le
  dsimp only
  by_cases hi : i ∈ E
  · rw [indicator_of_mem hi,if_pos (show hits (p.piece i) S from ⟨z i,hi⟩)]
  rw [indicator_of_notMem hi]
  split <;> norm_num

end Draw

theorem Sep.power (p : Sep D a) (k : ℕ) (pos : 0 ≤ a) (small : a ≤ 1)
    (hn : 0 < n) (room : toll D + k*(p.extra+toll D) < n) {v : ℕ} (high : v ≤ k*n)
    (z : (p.restart n k).A → unitInterval) (x : ℝ) :
    (p.restart n k).ν.real {i | (((p.restart n k).piece i).act (z i):ℝ) ∈
      Icc x (x+period v)} ≤ (2:ℝ)^(-a*v+2*n) := by
  let S := {y : unitInterval | (y:ℝ) ∈ Icc x (x+period v)}
  let g := fun U : Piece G => if hits U S then (1:ℝ) else 0
  have cap : ∀ U, g U ≤ 1 := by intro U; unfold g; split <;> norm_num
  have miss : ∀ U, ¬ hits U S → g U ≤ 0 := fun U h => (if_neg h).le
  have ok : charge D (Piece.empty G) + k*(p.extra+toll D) < n := by
    rwa [charge,empty_cost,zero_add]
  have h := (p.tape pos n k).power (P := Piece.empty G)
    (icc_narrow x v) cap miss hn pos small high ok
  simp only [Piece.empty_left,tolerance,neg_sub] at h
  rw [show -a*v+2*n = 2*n-a*v by ring]
  exact (p.restart n k).transfer z S h

end CutOverlaps.History.Tail
