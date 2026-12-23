import CutOverlaps.PacketGainDirect

/-! The old contribution is uniform in all choices made in the new
packet. In particular the new alphabet and the label can vary with n. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Defect Angles Line

variable {α : Type*} [Monoid α] {S : Pressure.System α}
    {K : Set unitInterval} {p : ℕ → α → ℝ}

open Filter Phase TestGeometry

theorem copies_top (Q : Packet) {b : ℝ} (hb : 0 < b) :
    Tendsto (Q.copies b) atTop atTop := by
  refine tendsto_atTop.2 fun j => ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((j:ℝ) * Q.slots / b))] with n high
  have h := Q.enough_slots b n
  rw [Nat.cast_mul] at h
  exact Nat.cast_le.mp (le_of_mul_le_mul_right (((div_le_iff₀' hb).mp high).trans h)
    Q.slots_cast_pos)

theorem copies_error (Q : Packet) {b τ : ℝ} (hb : 0 < b) (ht : 0 < τ) {n : ℕ}
    (hn : Q.slots ≤ n) :
    τ/(b+1) * Q.copies b n ≤ τ*n := by
  have h := Q.slots_upper hb.le hn
  have one : (1 : ℝ) ≤ Q.slots := by exact_mod_cast Q.slots_pos
  rw [Nat.cast_mul] at h
  have cap := (le_mul_of_one_le_right (Nat.cast_nonneg (Q.copies b n)) one).trans h
  exact (mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ τ/(b+1))).trans_eq
    (by rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)])

def Reports (o : Source K) (c m : ℕ) {V : Type} (v : Word o.A m → V) : Prop :=
  ∃ z ∈ Line.segment, ∀ x y, v x = v y →
    dist (product o.f x z) (product o.f y z) ≤ period (c*m)

theorem recovery_threshold (o : Source K) {b τ : ℝ} (hb : 0 < b) (ht : 0 < τ)
    {c : ℕ} (fast : o.data.lyapunov < c) :
    ∀ᶠ n : ℕ in atTop, let m := o.data.copies b n
      ∀ (q : Source K) (π : q.A → Word o.A m),
        MeasurePreserving π q.ν (marginal (bernoulli o.ν) m) →
        ∀ {V : Type} (v : Word o.A m → V), Reports o c m v →
        m * o.data.information ≤ entropy q.paths univ (symbol (v ∘ π)) (blank _) + τ*n := by
  have pos : 0 < τ/(b+1) := by positivity
  have transfer := transferred.{0,0,0} o.ν o.model o.sys fast pos
  filter_upwards [(copies_top o.data hb).eventually transfer,
    eventually_ge_atTop o.data.slots] with n recover large
  intro m q π mp V v report
  obtain ⟨z,hz,known⟩ := report
  exact (recover z hz v known q.ν π mp).trans (add_le_add le_rfl
    (copies_error o.data hb ht large))

end DistinctPressure.PacketGain
