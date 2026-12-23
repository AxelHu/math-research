import CutOverlaps.HistoryNormalReduction
import CutOverlaps.HistoryDiskTransfer
import CutOverlaps.WordDistortion

/-! One choice of constants on the enlarged test set. All words
in this section are physical lists with the outer map first. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Disks
open Distortion Phase
variable {f g : ℂ → ℂ} {a b c z u : ℂ} {R r M m L t ε : ℝ} {k n : ℕ}

open Sets RealMultipliers Components MobiusOverlaps.Cuts
variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ}
  {Ω K I V : Set ℂ} {q : ℂ} {D : ℝ} {F : OpenFamily Ω φ} {i : A} {w : List A}


structure Ground (F : OpenFamily Ω φ) (K : Set ℂ) (D : ℝ) (I V : Set ℂ) (i : A) (q : ℂ) where
  base : Normal F K D I V i q
  data : Data φ V
  h : ℝ
  pos : 0 < h
  unit : h ≤ 1
  room : closedBall (0:ℂ) h ⊆ I
  margin : ∀ x ∈ I, closedBall x h ⊆ V
  C : ℝ
  one : 1 ≤ C
  bound : ∀ z ∈ Ω, ‖z‖ ≤ C
  P : ℕ
  positive : 0 < P
  cost : ∀ n : ℕ, period (P*n) ≤ (data.C⁻¹)^n

theorem ground (p : Normal F K D I V i q) : Nonempty (Ground F K D I V i q) := by
  obtain ⟨d⟩ := Distortion.analytic p.sys p.sys.compact (Subset.refl V)
    (fun j => (p.sys.forward j).mono_right p.sys.sub)
    (fun j => (F.letter j).hol.mono p.inside) p.derivative
  obtain ⟨h,pos,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp p.room)
  obtain ⟨r,pr,thick⟩ := p.compact.exists_cthickening_subset_open isOpen_interior p.sys.inside
  obtain ⟨C,bound⟩ := isBounded_iff_forall_norm_le.mp p.bounded
  obtain ⟨P,pp,cost⟩ := Jet.power_slope (inv_pos.mpr (zero_lt_one.trans_le d.big))
  refine ⟨p,d,min (min h r) 1,lt_min (lt_min pos pr) one_pos,min_le_right _ _,
    (closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_left _ _))).trans sub,
    ?_,max 1 C,le_max_left _ _,fun z hz => (bound z hz).trans (le_max_right _ _),P,pp,cost⟩
  intro z hz
  refine (closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_right h r))).trans ?_
  exact (closedBall_subset_cthickening hz r).trans (thick.trans interior_subset)

namespace Ground
variable (p : Ground F K D I V i q)
include p

theorem origin : 0 ∈ I := p.room (mem_closedBall_self p.pos.le)

theorem stays (w : List A) : MapsTo (RealMultipliers.word φ w) I I :=
  invariant_word (fun j => (p.base.sys.forward j).mono_left p.base.sys.sub) w

theorem wide (w : List A) : MapsTo (RealMultipliers.word φ w) V V :=
  invariant_word p.data.forward w

theorem slope (w : List A) (hz : z ∈ V) :
    period (p.P*w.length) ≤ ‖deriv (RealMultipliers.word φ w) z‖ ∧
    ‖deriv (RealMultipliers.word φ w) z‖ ≤ 1 := by
  letI : Nonempty A := ⟨i⟩
  obtain ⟨v,eq⟩ := one_block φ (w := w) rfl
  rw [←eq]
  refine ⟨(p.cost _).trans ?_,(p.data.derivative_upper _ (extend v) hz).trans ?_⟩
  · rw [inv_pow,inv_le_iff_one_le_mul₀ (pow_pos (zero_lt_one.trans_le p.data.big) _)]
    rw [mul_comm]
    exact p.data.derivative_lower w.length (extend v) hz
  exact pow_le_one₀ p.data.small.1.le p.data.small.2.le


end Ground

end CutOverlaps.History.Disks
