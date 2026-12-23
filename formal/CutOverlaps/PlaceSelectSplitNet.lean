import CutOverlaps.PlaceSelectSplitRate
import CutOverlaps.HistoryTailNet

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
    {U W H : List A} {a b t : ℝ} {x y : ℂ}

local notation "run" => RealMultipliers.word φ

open Metric
open scoped NNReal ENNReal

theorem net (compact : IsCompact K) (n : ℕ) :
    ∃ V : Finset ℂ, (V : Set ℂ) ⊆ K ∧
      (V : Set ℂ).Pairwise (fun x y => 4*period n < dist x y) ∧
      ∀ r : ℝ≥0, (r:ℝ) = 4*period n → coveringNumber r K ≤ V.card := by
  let ε : ℝ≥0 := ⟨2*period n,mul_nonneg (by norm_num) (period_pos _).le⟩
  have hε : ε ≠ 0 := ne_of_gt (show (0:ℝ) < 2*period n from mul_pos (by norm_num) (period_pos _))
  obtain ⟨W,_,fin,cover⟩ := exists_finite_isCover_of_isCompact hε compact
  have ht : packingNumber (2*ε) K ≠ ⊤ :=
    ne_of_lt (((packingNumber_two_mul_le_externalCoveringNumber ε K).trans
      cover.externalCoveringNumber_le_encard).trans_lt fin.encard_lt_top)
  obtain ⟨C,sub,finite,gap,eq⟩ := exists_set_encard_eq_packingNumber ht
  have width : ((2*ε:ℝ≥0):ℝ) = 4*period n := by
    rw [NNReal.coe_mul,NNReal.coe_ofNat]
    change (2:ℝ)*(2*period n) = _
    ring
  refine ⟨finite.toFinset,by rwa [finite.coe_toFinset],?_,?_⟩
  · rw [finite.coe_toFinset]
    intro x hx y hy ne
    have h : ((2*ε:ℝ≥0):ℝ≥0∞) < edist x y := gap hx hy ne
    rw [edist_dist,← ENNReal.ofReal_coe_nnreal,width] at h
    exact lt_of_not_ge (fun le => h.not_ge (ENNReal.ofReal_le_ofReal le))
  · intro r hr
    have e : r = 2*ε := NNReal.eq (hr.trans width.symm)
    rw [e,←finite.encard_eq_coe_toFinset_card,eq]
    exact coveringNumber_le_packingNumber _ _

theorem rich (compact : IsCompact K) (pos : 0 ≤ a) (small : a < (dimH K).toReal) (b : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ V : Finset ℂ, (V : Set ℂ) ⊆ K ∧
      (V : Set ℂ).Pairwise (fun x y => 4*period n < dist x y) ∧
      1 ≤ (V.card:ℝ)*tolerance (a*(n+b)) := by
  by_contra! no
  have h : Pressure.Covers.Occasional K a := by
    refine ⟨(4:ℝ)^a * (2:ℝ)^(a*b),fun δ hδ => ?_⟩
    obtain ⟨n,hn,lt⟩ := ((eventually_ge_atTop (1:ℕ)).and
      (Ball.periods_zero.eventually_lt_const (show (0:ℝ) < δ/4 from by positivity))).exists
    obtain ⟨V,sub,gap,card⟩ := net compact n
    have hp : 0 < 4*period n := mul_pos (by norm_num) (period_pos _)
    let r : ℝ≥0 := ⟨4*period n,hp.le⟩
    refine ⟨r,hp,by change 4*period n < δ; linarith only [lt],V.card,card r rfl,?_⟩
    change (V.card:ℝ) * (4*period n)^a ≤ _
    rw [Tail.scaled_power n a b,mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (no n hn V sub gap).le
  have bound := h.dimH_le pos
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top bound
  rw [ENNReal.toReal_ofReal pos] at he
  exact small.not_ge he

end Split

end CutOverlaps.History.Sets
