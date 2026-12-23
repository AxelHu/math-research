import CutOverlaps.PlaceSelectSplitCover

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Split
open Cells DistinctPressure DistinctPressure.PacketGain
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {a b c δ e t : ℝ} {x y : ℂ}

local notation "run" => RealMultipliers.word φ

variable {s : ℕ} {T R : Test A}

variable {μ : Measure K} {S : Set K} {u v N : ℕ}

theorem Tape.peel (h : Tape d n a k c T) (fixed : stationary d.base.core μ T) (mS : MeasurableSet S)
    (step : 1 ≤ k*(n:ℝ)) (base : ∀ U : List A, (u:ℝ) < loss φ I U + k*n →
      loss φ I U ≤ u+c+tax d → μ.real (act d.base.core U ⁻¹' S) ≤ b)
    (P : List A) (early : loss φ I P ≤ u+c+tax d) : μ.real (act d.base.core P ⁻¹' S) ≤ b := by
  have go (m : ℕ) (U : List A) (cap : loss φ I U ≤ u+c+tax d)
      (fuel : (u:ℝ) < loss φ I U+m) : μ.real (act d.base.core U ⁻¹' S) ≤ b := by
    induction m generalizing U with
    | zero =>
      exact base U (by rw [Nat.cast_zero] at fuel; linarith only [fuel,step]) cap
    | succ m ih =>
      rcases lt_or_ge (u:ℝ) (loss φ I U+k*n) with done | more
      · exact base U done cap
      rw [fixed _ ((act_continuous d.base.core U).measurable mS)]
      change T (fun W => μ.real (act d.base.core W ⁻¹' (act d.base.core U ⁻¹' S))) ≤ _
      simp only [← preimage_comp,←act_append]
      refine h.bound ?_
      intro V low high
      apply ih (U ++ V)
      · unfold tax
        linarith only [more,high,cost_upper d U V,toll_nn d]
      rw [Nat.cast_succ] at fuel
      linarith only [step,fuel,low,cost_lower d U V]
  exact go (u+1) P early (by rw [Nat.cast_succ]; linarith only [loss_nn d P])

theorem split_point (hn : 0 < n) (P : List A) (late : (u:ℝ) < loss φ I P + k*n)
    (early : loss φ I P ≤ u+c+tax d) (nn : 0 ≤ c) :
    ∃ j : ℕ, j ≤ k ∧ (u:ℝ) ≤ loss φ I P+j*n ∧ fee d P + j*n ≤ u+c+2*tax d+n := by
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have taxLe := tax_nn d
  by_cases reached : (u:ℝ) ≤ loss φ I P
  · refine ⟨0,Nat.zero_le _,by simpa using reached,?_⟩
    unfold fee
    rw [Nat.cast_zero,zero_mul]
    linarith only [early,pn,taxLe]
  let j := ⌈((u:ℝ)-loss φ I P)/n⌉₊
  have le : j ≤ k := Nat.ceil_le.mpr ((div_le_iff₀ pn).mpr (by linarith only [late]))
  have low : (u:ℝ)-loss φ I P ≤ j*n := (div_le_iff₀ pn).mp (Nat.le_ceil _)
  have high := (Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr (not_le.mp reached).le)
    pn.le))
  have more : (j:ℝ)-1 < ((u:ℝ)-loss φ I P)/n := by
    unfold j
    linarith only [high]
  refine ⟨j,le,by linarith only [low],?_⟩
  unfold fee
  linarith only [nn,taxLe,(lt_div_iff₀ pn).mp more]

theorem Tape.many [IsProbabilityMeasure μ] (h : Tape d n a k c T)
    (fixed : stationary d.base.core μ T) (mS : MeasurableSet S) (cov : Cover d S u (u+N) b)
    (hn : 0 < n) (hk : 0 < k) (count : k+l ≤ m*k)
    (width : l*(n:ℝ)+n+c+2*tax d+m*c+reach d+1 < N)
    (P : List A) (small : loss φ I P ≤ c+tax d) :
    μ.real (act d.base.core P ⁻¹' S) ≤ b*tolerance (l*a) := by
  have step : 1 ≤ k*(n:ℝ) := by exact_mod_cast Nat.mul_pos hk hn
  refine h.peel (u := u+reach d) fixed mS step ?_ P
    (by linarith only [small,Nat.cast_nonneg (α := ℝ) (u+reach d)])
  intro U late early
  obtain ⟨j,jk,deep,tight⟩ := split_point hn U late early h.extra
  obtain ⟨R,hr,fix⟩ := h.iterate fixed m
  rw [fix _ ((act_continuous d.base.core U).measurable mS)]
  change R (fun W => μ.real (act d.base.core W ⁻¹' (act d.base.core U ⁻¹' S))) ≤ _
  simp only [← preimage_comp,←act_append]
  refine hr.cut U (g := fun W => μ.real (act d.base.core W ⁻¹' S)) (by omega : j ≤ m*k) ?_
  intro V e Q low fee ok
  exact ok.cover V μ cov (deep.trans low) (by omega : l ≤ m*k-j)
    (by rw [Nat.cast_add] at tight ⊢; linarith only [fee,tight,width])

end Split

end CutOverlaps.History.Sets
