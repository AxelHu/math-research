import CutOverlaps.HistoryTailRare
import CutOverlaps.PacketGainSampleSplit

/-! Upper increment for the actual stationary packet law. The
information paid is the information in the observation, not the
entropy of the packet's full record. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

variable {q : Source K} {u v : ℕ}

theorem seen_cells (q : Source K) (v : ℕ) :
    (bins v).read q.seed_measurable = PacketGain.location q.model v := by
  apply Cells.ext
  intro x
  ext y
  exact (bins_eq v (q.seed x) (q.seed y)).trans (PacketGain.location_at q.model v x y).symm

theorem seed_step (r : Original G q) (x : Path q.A) :
    q.seed x = (r.piece (x 0)).act (q.seed (shift 1 x)) := by
  apply Subtype.ext
  rw [q.seed_row x 1]
  exact r.action (x 0) _

theorem grid_step (r : Original G q) (deep : ∀ i, v ≤ (r.piece i).cost) (u : ℕ) :
    level q.seedLaw (u+v) ≤ level q.seedLaw u + q.data.information + three := by
  let W := words q.A 1
  let Y := (bins (u+v)).read q.seed_measurable
  let f := fun x => q.seed (shift 1 x)
  have mf : MeasurePreserving f q.paths q.seedLaw :=
    (show MeasurePreserving Prod.snd (q.ν.prod q.seedLaw) q.seedLaw from
      ⟨measurable_snd,Measure.snd_prod⟩).comp q.seed_joint
  let Z := (bins u).read mf.measurable
  have info : cmi q.paths W Y (blank _) ≤ q.data.information := by
    dsimp only [Y]
    rw [seen_cells]
    exact grid_bound q.ν q.model 1 _
  rw [cmi_symm,cmi,pair_unit] at info
  have billY : entropy q.paths univ Y (W.pair Z) ≤ three := by
    refine bill q.seed_measurable ?_
    intro x y h
    have same : y 0 = x 0 := symbol_known id x h.1
    have near := bin_dist (x := f x) (y := f y) (n := u) h.2
    rw [seed_step r x,seed_step r y,same,Angles.period_add,mul_comm]
    exact (forward _ _ _).trans
      (mul_le_mul (tolerance_anti (deep _)) near dist_nonneg (period_pos _).le)
  have hidden := entropy_mono q.paths MeasurableSet.univ Z
    (show W.refines (blank _) from fun x => by rw [blank_at]; exact subset_univ _)
  have nn := entropy_nonneg q.paths MeasurableSet.univ Z (W.pair Y)
  have id := balance q.paths univ Y W Z
  have upper : H q.paths Y ≤ H q.paths Z + q.data.information + three := by
    unfold H
    linarith only [info,hidden,nn,id,billY]
  rw [level,level,←pull q.seed_map,←pull mf]
  exact upper

theorem lyapunov (D : Distortion.Data G.map Line.segment) (r : Original G q)
    (high : ∀ i, (r.piece i).cost ≤ b) : q.data.lyapunov ≤ b+toll D := by
  have le (x : Path q.A) : q.model.observation.speed x ≤ b+toll D := by
    let i := x 0
    have ext : Extends (r.piece i).act (q.f i) :=
      ⟨fun z => (r.action i z).symm,fun z hz => (q.sys.analytic i z hz).differentiableAt⟩
    let z : unitInterval := ⟨q.model.observation.point (shift 1 x),q.model.coded (shift 1 x)⟩
    exact ((word_scale D (r.piece i).value.property).loss ext z).trans
      (add_le_add_left (high i) _)
  have h := integral_mono q.speed_integrable (integrable_const _) le
  rwa [q.speed_mean,integral_const,probReal_univ,one_smul] at h

theorem base_increment (D : Distortion.Data G.map Line.segment) (r : Original G q)
    (compact : IsCompact K) (live : K.Nonempty)
    (deep : ∀ i, v ≤ (r.piece i).cost) (high : ∀ i, (r.piece i).cost ≤ v+c)
    (small : (dimH K).toReal ≤ 1) (u : ℕ) :
    level q.seedLaw (u+v) ≤ level q.seedLaw u + (dimH K).toReal*v+c+toll D+three := by
  have up := (q.below compact live).trans
    (mul_le_mul_of_nonneg_left (lyapunov D r high) ENNReal.toReal_nonneg)
  have nn : 0 ≤ c := by
    have fee := (deep (Classical.arbitrary _)).trans (high _)
    linarith only [fee]
  have bill' := mul_le_of_le_one_left (add_nonneg nn (toll_nn D)) small
  linarith only [grid_step r deep u,up,bill']

end CutOverlaps.History.Tail
