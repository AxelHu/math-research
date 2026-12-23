import CutOverlaps.HistoryScanExcept

/-! The information of the first l full records is l times
the limiting one-record information. The unread tail has the
same strong-stationary law and is independent of the prefix. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

variable (q : Pack A) [Fintype A] (p : Normal F K D I V i r)

theorem fresh_grid (l v : ℕ) :
    entropy q.paths univ (Grid.moved (q.location p v) l) (CutOverlaps.words q.R l) =
      pointPrice q p v := by
  have h := (fresh q.ν (q.ahead p v) l).zero
  change cmi q.paths _ _ (blank _) = 0 at h
  rw [cmi_symm,cmi,pair_unit,sub_eq_zero] at h
  exact h.symm.trans (Clock.moved_price (records q) (q.location p v) l)

theorem visible (l v : ℕ) :
    pointPrice q p v - entropy q.paths univ (q.location p v) (CutOverlaps.words q.R l) ≤
      l * q.limit p := by
  let s := (q.model p).observation
  have eq := s.info_eq s.on_core (Presentation.injective_inner (q.model p).system)
    (Line.bernoulli q.ν) l
  rw [tail_zero q.ν _ (s.reads_future s.on_core),add_zero] at eq
  rw [q.projected p]
  have lim : cmi q.paths (CutOverlaps.words q.R l) (q.location p v) (blank _) ≤
      (q.seen p).pointInfo (Line.bernoulli q.ν) l := by
    obtain ⟨Y,hy⟩ := (q.model p).observation.grid_reading (q.model p).observation.on_core
      (q.offset p) v
    have e : trivialCells q.R = blank _ := Cells.ext (fun z => (blank_at z).symm)
    rw [cmi,pair_unit,CutOverlaps.Observation.pointInfo,entropyOf,e]
    apply sub_le_sub_left
    rw [Pack.location,show (q.code p).cell (q.offset p) v = (q.seen p).read Y from hy.symm]
    exact (q.seen p).alone_read (Line.bernoulli q.ν) _ Y
  rw [cmi_symm,cmi,pair_unit] at lim
  exact lim.trans_eq eq

theorem grid_difference {v u : ℕ} (R : Cells (Path q.R)) (le : u ≤ v) :
    entropy q.paths univ (q.location p v) R ≤
      (((v-u:ℕ):ℝ)+3)*2 + entropy q.paths univ (q.location p u) R := by
  refine (Shared.signal q.paths _ _ (q.location p u)).trans (add_le_add ?_ le_rfl)
  rw [show ((v-u:ℕ):ℝ)+3 = ((v-u+1:ℕ):ℝ)+2 by push_cast;ring]
  refine read q p ?_
  intro x y h
  rw [pow_succ',mul_assoc,Clock.shift_period (Nat.sub_le _ _),Nat.sub_sub_self le]
  exact q.size p h.2


end CutOverlaps.History.Sets.Scan
