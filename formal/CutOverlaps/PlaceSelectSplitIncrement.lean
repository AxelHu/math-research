import CutOverlaps.PlaceSelectSplitWide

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

variable (p : Normal F K D I V i r) (q : Pack A)
    {u v : ℕ}

theorem natural_grid (v : ℕ) :
    (bins K v).read (q.seed_measurable p) = (q.code p).cell 0 v := by
  apply Cells.ext
  intro x
  ext y
  rw [(q.code p).cell_iff]
  change q.seed p y ∈ (bins K v).atPoint (q.seed p x) ↔ _
  rw [bins_eq p.core.compact,Lens.square,Lens.square,Prod.mk.injEq]
  simp only [q.coords p,Bool.forall_bool,cond_false,cond_true,Pack.seed]

theorem information (v : ℕ) :
    q.singleInfo ((bins K v).read (q.seed_measurable p)) ≤ q.limit p := by
  obtain ⟨Y,hy⟩ := (q.model p).observation.grid_reading (q.model p).observation.on_core 0 v
  have e : trivialCells q.R = blank _ := Cells.ext (fun z => (blank_at z).symm)
  rw [natural_grid,Pack.singleInfo,cmi,pair_unit,Pack.limit,
    CutOverlaps.Observation.pointInfo,entropyOf,e]
  apply sub_le_sub_left
  rw [show (q.code p).cell 0 v = (q.seen p).read Y from hy.symm]
  exact (q.seen p).alone_read (Line.bernoulli q.ν) _ Y

theorem seed_step (x : Path q.R) :
    (q.seed p x:ℂ) = run (q.word (x 0)) (q.seed p (shift 1 x)) := by
  have h := q.split p 1 x
  rw [q.row_path] at h
  simpa [composeMaps,Pack.seed,Pack.map] using h.symm

variable (d₀ : Disks.Ground F K D I V i r)

theorem grid_step (deep : ∀ i, v ≤ loss φ I (q.word i)) (u : ℕ) :
    level (q.seedLaw d₀.base) (u+v) ≤ level (q.seedLaw d₀.base) u + q.limit d₀.base + price d₀ := by
  let W := CutOverlaps.words q.R 1
  let Y := (bins K (u+v)).read (q.seed_measurable d₀.base)
  let f := fun x => q.seed d₀.base (shift 1 x)
  have mf : MeasurePreserving f q.paths (q.seedLaw d₀.base) :=
    (show MeasurePreserving Prod.snd (q.ν.prod (q.seedLaw d₀.base)) (q.seedLaw d₀.base) from
      ⟨measurable_snd,Measure.snd_prod⟩).comp (q.seed_joint d₀.base)
  let Z := (bins K u).read mf.measurable
  have info : cmi q.paths W Y (blank _) ≤ q.limit d₀.base := information d₀.base q _
  rw [cmi_symm,cmi,pair_unit] at info
  have billY : entropy q.paths univ Y (W.pair Z) ≤ price d₀ := by
    refine wide_bill d₀ (q.seed_measurable d₀.base) ?_
    intro x y h
    have same : y 0 = x 0 := symbol_known id x h.1
    have near := bin_dist d₀.base.core.compact (x := f x) (y := f y) (n := u) h.2
    rw [seed_step d₀.base q x,seed_step d₀.base q y,same]
    exact forward d₀ _ (interior_subset (d₀.base.sub (f x).property))
      (interior_subset (d₀.base.sub (f y).property)) (deep _) near
  have hidden := entropy_mono q.paths MeasurableSet.univ Z
    (show W.refines (blank _) from fun x => by rw [blank_at]; exact subset_univ _)
  have nn := entropy_nonneg q.paths MeasurableSet.univ Z (W.pair Y)
  have id := balance q.paths univ Y W Z
  have high : Tail.H q.paths Y ≤ Tail.H q.paths Z + q.limit d₀.base + price d₀ := by
    unfold Tail.H
    linarith only [info,hidden,nn,id,billY]
  rw [level,level,←Tail.pull (q.seed_map d₀.base),←Tail.pull mf]
  exact high

theorem lyapunov (high : ∀ i, fee d₀ (q.word i) ≤ b) : q.chi φ ≤ b := by
  have le (x : Path q.R) : q.speed φ x ≤ b := by
    refine (upper d₀ (q.word (x 0)) (interior_subset
      (d₀.base.sub (q.mem d₀.base (shift 1 x))))).trans ?_
    unfold charge
    have hi := high (x 0)
    unfold fee tax at hi
    linarith only [hi,toll_nn d₀]
  have h := integral_mono (q.integrable d₀.base) (integrable_const _) le
  rwa [integral_const,probReal_univ,one_smul] at h

theorem base_increment (deep : ∀ i, v ≤ loss φ I (q.word i))
    (high : ∀ i, fee d₀ (q.word i) ≤ v+c) (small : (dimH K).toReal ≤ 2) (u : ℕ) :
    level (q.seedLaw d₀.base) (u+v) ≤ level (q.seedLaw d₀.base) u +
      (dimH K).toReal*v+2*c+price d₀ := by
  have up := (q.rate d₀.base).2.trans
    (mul_le_mul_of_nonneg_left (lyapunov q d₀ high) ENNReal.toReal_nonneg)
  have nn : 0 ≤ c := by
    let i := Classical.arbitrary q.R
    have hi := high i
    unfold fee at hi
    linarith only [deep i,hi,tax_nn d₀]
  linarith only [grid_step q d₀ deep u,up,mul_le_mul_of_nonneg_right small nn]

end Split

end CutOverlaps.History.Sets
