import CutOverlaps.PairOpenChart

/-! On arbitrary open domains, conjugacy preserves both words
and periodic multipliers. In particular every nonempty word has
exactly one fixed point and it is strictly attracting. -/

noncomputable section
open Filter Set Topology Function
namespace RealMultipliers.OpenFamily

variable {Ω U : Set ℂ} {h k : ℂ → ℂ} {ι : Type*} {φ : ι → ℂ → ℂ}
    (F : OpenFamily Ω φ)

include F

theorem maps (w : List ι) : MapsTo (word φ w) Ω Ω := by
  induction w with
  | nil => exact mapsTo_id _
  | cons i w ih => exact (F.letter i).maps.comp ih

theorem hol (w : List ι) : AnalyticOnNhd ℂ (word φ w) Ω := by
  induction w with
  | nil => exact analyticOnNhd_id
  | cons i w ih => exact (F.letter i).hol.comp ih (F.maps w)

variable (C : Chart Ω U h k)

include C in
theorem words (w : List ι) {z : ℂ} (hz : z ∈ Ω) :
    word (conjugate h k φ) w (h z) = h (word φ w z) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [word,comp_apply,ih,conjugate,comp_apply,comp_apply,C.left (F.maps w hz)]
    rfl

include C in
theorem fixed_iff (w : List ι) {z : ℂ} (hz : z ∈ Ω) :
    word (conjugate h k φ) w (h z) = h z ↔ word φ w z = z := by
  rw [F.words C w hz]
  exact ⟨C.left.injOn (F.maps w hz) hz,congrArg h⟩

include C in
theorem multiplier (w : List ι) {z : ℂ} (hz : z ∈ Ω) (fixed : word φ w z = z) :
    deriv (word (conjugate h k φ) w) (h z) = deriv (word φ w) z := by
  have key := C.transport_deriv (F.hol w) (F.maps w) (fun _ hx => F.words C w hx) hz
  rw [fixed,mul_comm (deriv h z)] at key
  exact mul_right_cancel₀ (C.nonzero hz) key

include C in
theorem all_real : AllReal Ω φ ↔ AllReal U (conjugate h k φ) := by
  constructor
  · intro yes w hw y hy fixed
    have z := C.backward hy
    have fix := (F.fixed_iff C w z).mp (by rw [C.right hy]; exact fixed)
    have reading := F.multiplier C w z fix
    rw [C.right hy] at reading
    rw [reading]
    exact yes w hw _ z fix
  intro yes w hw z hz fixed
  rw [←F.multiplier C w hz fixed]
  exact yes w hw _ (C.forward hz) ((F.fixed_iff C w hz).mpr fixed)

theorem fixed_point (w : List ι) (hw : w ≠ []) :
    (∃! p, p ∈ Ω ∧ word φ w p = p) ∧
    ∀ p ∈ Ω, word φ w p = p → 0 < ‖deriv (word φ w) p‖ ∧ ‖deriv (word φ w) p‖ < 1 := by
  obtain ⟨x,hx⟩ := F.conn.nonempty
  obtain ⟨U,h,k,C,G,_⟩ := F.bounded_at hx
  have E := G.embeds w hw
  obtain ⟨y,⟨hy,fixed⟩,unique⟩ := E.unique_fixed G.domain
  constructor
  · refine ⟨k y,⟨C.backward hy,(F.fixed_iff C w (C.backward hy)).mp ?_⟩,?_⟩
    · rw [C.right hy]
      exact fixed
    rintro z ⟨hz,fix⟩
    have eq := unique (h z) ⟨C.forward hz,(F.fixed_iff C w hz).mpr fix⟩
    exact (C.left hz).symm.trans (congrArg k eq)
  intro p hp fp
  rw [←F.multiplier C w hp fp]
  exact ⟨norm_pos_iff.mpr (no_critical G.domain.op E.hol E.inj (C.forward hp)),
    E.small G.domain (C.forward hp) ((F.fixed_iff C w hp).mpr fp)⟩

end RealMultipliers.OpenFamily
