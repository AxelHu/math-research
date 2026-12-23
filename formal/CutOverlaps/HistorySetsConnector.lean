import CutOverlaps.HistorySetsRetain

/-! Fixed-length right connectors. Analytic continuation gives
right cancellation and the scale distortion is uniform in the
choice of the connector and in the retained subset. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

variable {L d k : ℕ} {u v z : Function.End Ω}

variable {E : Finset (Function.End Ω)}

def append (E : Finset (Function.End Ω)) (u : Function.End Ω) :=
  E.image fun a => a*u

omit [Nonempty A] in
theorem right_cancel (ha : a ∈ level F n) (hb : b ∈ level F m) (hu : u ∈ level F L)
    (eq : a*u = b*u) : a = b := by
  obtain ⟨p,hp⟩ := F.conn.nonempty
  apply act_ext.mp
  refine (hol F ha).eqOn_of_preconnected_of_eventuallyEq (hol F hb)
    F.conn.isPreconnected (into u hp) ?_
  rw [←(hol F hu p hp).hasStrictDerivAt.map_nhds_eq (regular F hu hp)]
  apply eventually_map.mpr
  filter_upwards [F.op.mem_nhds hp] with z hz
  have h := act_ext.mpr eq hz
  rw [act_mul _ _ hz,act_mul _ _ hz] at h
  exact h

omit [Nonempty A] in
theorem append_mem (sub : E ⊆ level F n) (hu : u ∈ level F L) :
    append E u ⊆ level F (n+L) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  rw [level_add]
  exact Finset.mul_mem_mul (sub hb) hu

namespace Core
variable (c : Core F K)
include c

theorem connector (hs : 0 ≤ s) (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ E ⊆ level F n, ∀ u ∈ level F L,
      C * part E (scale K) s ≤ part (append E u) (scale K) s := by
  obtain ⟨q⟩ := c.control
  obtain ⟨r,hr,_,low⟩ := c.exponential_lower
  have pos := div_pos (pow_pos hr L) q.pos
  refine ⟨_,Real.rpow_pos_of_pos pos s,?_⟩
  filter_upwards [eventually_ge_atTop q.N] with n hn
  intro E sub u hu
  have unique : InjOn (fun a => a*u) (E : Set (Function.End Ω)) :=
    fun _ hx _ hy eq => right_cancel (sub hx) (sub hy) hu eq
  rw [part,part,append,Finset.sum_image unique,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  rw [←Real.mul_rpow pos.le (c.pos (sub ha)).le]
  refine Real.rpow_le_rpow (mul_pos pos (c.pos (sub ha))).le ?_ hs
  rw [div_mul_eq_mul_div,div_le_iff₀' q.pos,mul_comm (r^L)]
  exact (mul_le_mul_of_nonneg_left (low L _ hu) (c.pos (sub ha)).le).trans
    (q.quasi c hn (sub ha) hu)

end Core

end CutOverlaps.History.Sets
