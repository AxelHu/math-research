import CutOverlaps.HistoryTailCover

/-! Peel whole packets until the target scale is within one packet.
The test uses the scale of the actual accumulated prefix, so the
distortion allowance does not grow with the starting level. -/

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

variable {μ : Measure unitInterval} {S : Set unitInterval} {u v N : ℕ}

theorem Tape.peel (h : Tape D n a k c T) (fixed : stationary μ T) (mS : MeasurableSet S)
    (step : 1 ≤ k*(n:ℝ)) (base : ∀ U : Piece G, (u:ℝ) < U.cost + k*n →
      U.cost ≤ u+c+toll D → μ.real (U.act ⁻¹' S) ≤ b)
    (P : Piece G) (early : P.cost ≤ u+c+toll D) : μ.real (P.act ⁻¹' S) ≤ b := by
  have go (m : ℕ) (U : Piece G) (cap : U.cost ≤ u+c+toll D)
      (fuel : (u:ℝ) < U.cost+m) : μ.real (U.act ⁻¹' S) ≤ b := by
    induction m generalizing U with
    | zero =>
      exact base U (by rw [Nat.cast_zero] at fuel; linarith only [fuel,step]) cap
    | succ m ih =>
      rcases lt_or_ge (u:ℝ) (U.cost+k*n) with done | more
      · exact base U done cap
      rw [fixed _ ((act_continuous U).measurable mS)]
      refine h.bound ?_
      intro V low high
      apply ih (U.join V)
      · unfold toll
        linarith only [more,high,Piece.cost_upper D U V]
      rw [Nat.cast_succ] at fuel
      linarith only [step,fuel,low,Piece.cost_lower U V]
  exact go (u+1) P early (by rw [Nat.cast_succ]; linarith only [cost_nn P])

theorem split_point (hn : 0 < n) (P : Piece G) (late : (u:ℝ) < P.cost + k*n)
    (early : P.cost ≤ u+c+toll D) (nn : 0 ≤ c) :
    ∃ j : ℕ, j ≤ k ∧ (u:ℝ) ≤ P.cost+j*n ∧ charge D P + j*n ≤ u+c+2*toll D+n := by
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have fee := toll_nn D
  by_cases reached : (u:ℝ) ≤ P.cost
  · refine ⟨0,Nat.zero_le _,by simpa using reached,?_⟩
    unfold charge
    rw [Nat.cast_zero,zero_mul]
    linarith only [early,pn,fee]
  let j := ⌈((u:ℝ)-P.cost)/n⌉₊
  have le : j ≤ k := Nat.ceil_le.mpr ((div_le_iff₀ pn).mpr (by linarith only [late]))
  have low : (u:ℝ)-P.cost ≤ j*n := (div_le_iff₀ pn).mp (Nat.le_ceil _)
  have high := (Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr (not_le.mp reached).le)
    pn.le))
  have more : (j:ℝ)-1 < ((u:ℝ)-P.cost)/n := by
    unfold j
    linarith only [high]
  refine ⟨j,le,by linarith only [low],?_⟩
  unfold charge
  linarith only [nn,fee,(lt_div_iff₀ pn).mp more]

theorem Tape.many [IsProbabilityMeasure μ] (h : Tape D n a k c T)
    (fixed : stationary μ T) (mS : MeasurableSet S) (cov : Cover (G := G) S u (u+N) b)
    (hn : 0 < n) (hk : 0 < k) (count : k+l ≤ m*k)
    (width : l*(n:ℝ)+n+c+2*toll D+m*c < N)
    (P : Piece G) (small : P.cost ≤ c+toll D) :
    μ.real (P.act ⁻¹' S) ≤ b*tolerance (l*a) := by
  have step : 1 ≤ k*(n:ℝ) := by exact_mod_cast Nat.mul_pos hk hn
  refine h.peel (u := u) fixed mS step ?_ P (by linarith only [small,Nat.cast_nonneg (α := ℝ) u])
  intro U late early
  obtain ⟨j,jk,deep,tight⟩ := split_point hn U late early h.extra
  obtain ⟨R,hr,fix⟩ := h.iterate fixed m
  rw [fix _ ((act_continuous U).measurable mS)]
  refine hr.cut U (g := fun W => μ.real (W.act ⁻¹' S)) (by omega : j ≤ m*k) ?_
  intro V e Q low fee ok
  exact ok.cover V μ cov (deep.trans low) (by omega : l ≤ m*k-j)
    (by rw [Nat.cast_add]; linarith only [fee,tight,width])

end CutOverlaps.History.Tail
