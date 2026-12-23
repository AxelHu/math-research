import CutOverlaps.PlaceSelectSplitWindow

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

theorem ball_narrow (x : ℂ) (v : ℕ) :
    Narrow {y : K | dist (y:ℂ) x ≤ period v} ((v:ℝ)-1) := by
  intro y hy z hz
  rw [Subtype.dist_eq]
  have h : (2:ℝ)*period v = tolerance ((v:ℝ)-1) := by
    simpa only [pow_one,Nat.cast_one] using (tolerance_cost 1 (v:ℝ))
  rw [←h,two_mul]
  exact (dist_triangle_right _ _ _).trans (add_le_add hy hz)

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

theorem Tape.power {v : ℕ} {P : List A} {S : Set K} {g : List A → ℝ}
    (h : Tape d n (a*n) k c T) (narrow : Narrow S ((v:ℝ)-1)) (cap : ∀ U, g U ≤ 1)
    (miss : ∀ U, ¬ hits d.base.core U S → g U ≤ 0) (hn : 0 < n)
    (pos : 0 ≤ a) (small : a ≤ 2) (high : v ≤ k*n)
    (room : fee d P + c+1 < n) :
    T (fun V => g (P ++ V)) ≤ tolerance (a*v-4*n) := by
  by_cases large : 2*n ≤ v
  · obtain ⟨l,hl,lo,up⟩ := slice_count hn large high
    have lo' : (l:ℝ)*n+n ≤ v := by exact_mod_cast lo
    have up' : (v:ℝ) ≤ l*n+2*n := by exact_mod_cast up
    refine (h.window P narrow cap miss hl (by linarith only [lo',room])).trans
      (tolerance_anti ?_)
    linarith only [mul_le_mul_of_nonneg_left up' pos,
      mul_le_mul_of_nonneg_right small (Nat.cast_nonneg n)]
  have top : (v:ℝ) ≤ 2*n := by exact_mod_cast (lt_of_not_ge large).le
  have nn : a*v-4*n ≤ 0 := sub_nonpos.mpr
    ((mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _)).trans (by linarith only [top]))
  exact (h.le (fun _ => cap _)).trans (by simpa [tolerance] using tolerance_anti nn)

namespace Draw

theorem transfer (p : Draw A) (z : p.X → K) (S : Set K)
    {b : ℝ} (bound : p.avg (fun U => if hits d.base.core U S then 1 else 0) ≤ b) :
    p.ν.real {i | act d.base.core (p.word i) (z i) ∈ S} ≤ b := by
  let E := {i | act d.base.core (p.word i) (z i) ∈ S}
  have me : MeasurableSet E := (Set.toFinite E).measurableSet
  have id : p.ν.real E = ∫ i, E.indicator (fun _ => (1:ℝ)) i ∂p.ν := by
    rw [integral_indicator me,setIntegral_const,smul_eq_mul,mul_one]
  rw [id,integral_fintype Integrable.of_finite]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) bound
  rw [smul_eq_mul,p.weight]
  apply mul_le_mul_of_nonneg_left _ (p.positive i).le
  dsimp only
  by_cases hi : i ∈ E
  · rw [indicator_of_mem hi,if_pos (show hits d.base.core (p.word i) S from ⟨z i,hi⟩)]
  rw [indicator_of_notMem hi]
  split <;> norm_num

end Draw

theorem Sep.power (p : Sep d a) (k : ℕ) (pos : 0 ≤ a) (small : a ≤ 2)
    (hn : 0 < n) (room : tax d + k*(p.extra+tax d)+1 < n) {v : ℕ} (high : v ≤ k*n)
    (z : (p.restart n k).X → K) (x : ℂ) :
    (p.restart n k).ν.real {i | dist (run ((p.restart n k).word i) (z i)) x ≤ period v} ≤
      tolerance (a*v-4*n) := by
  let S := {y : K | dist (y:ℂ) x ≤ period v}
  let g := fun U : List A => if hits d.base.core U S then (1:ℝ) else 0
  have cap : ∀ U, g U ≤ 1 := by intro U; unfold g; split <;> norm_num
  have miss : ∀ U, ¬ hits d.base.core U S → g U ≤ 0 := fun U h => (if_neg h).le
  have ok : fee d [] + k*(p.extra+tax d) + 1 < n := by
    rwa [fee,empty d,zero_add]
  have h := (p.tape pos n k).power (P := [])
    (ball_narrow x v) cap miss hn pos small high ok
  simp only [List.nil_append] at h
  exact (p.restart n k).transfer (d := d) z S h

end Split

end CutOverlaps.History.Sets
