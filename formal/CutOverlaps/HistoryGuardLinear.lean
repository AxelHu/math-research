import CutOverlaps.HistoryGuardSeries

/-! Exact slope and intercept arithmetic in the normalized plane. -/
noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {s : ℝ}
    {u w z : List A} {i j n : ℕ}

theorem lin_nil (q : Sim.Frame A) : lin q [] = 1 := rfl

theorem lin_cons (q : Sim.Frame A) (a : A) (w : List A) : lin q (a::w) = q.a a * lin q w :=
  rfl

theorem lin_append (q : Sim.Frame A) (w z : List A) :
    lin q (w++z) = lin q w * lin q z := by simp [lin]

theorem nonzero (q : Sim.Frame A) (w : List A) : lin q w ≠ 0 := by
  induction w with
  | nil => exact one_ne_zero
  | cons i w ih => exact mul_ne_zero (norm_pos_iff.mp (q.size i).1) ih

theorem norm_pos (q : Sim.Frame A) (w : List A) : 0 < ‖lin q w‖ :=
  norm_pos_iff.mpr (nonzero q w)

theorem norm_le (q : Sim.Frame A) (w : List A) : ‖lin q w‖ ≤ 1 := by
  induction w with
  | nil => rw [lin_nil,norm_one]
  | cons i w ih =>
    rw [lin_cons,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ih).trans (q.size i).2.le

theorem shift_nil (q : Sim.Frame A) : shift q [] = 0 := rfl

theorem shift_cons (q : Sim.Frame A) (a : A) (w : List A) :
    shift q (a::w) = q.a a * shift q w + q.b a := rfl

theorem affine (q : Sim.Frame A) (w : List A) (x : ℂ) :
    RealMultipliers.word q.map w x = lin q w * x + shift q w := by
  induction w with
  | nil => rw [lin_nil,shift_nil,one_mul,add_zero]; rfl
  | cons i w ih =>
    change q.a i * RealMultipliers.word q.map w x + q.b i = _
    rw [ih,lin_cons,shift_cons]
    ring

theorem shift_append (q : Sim.Frame A) (w z : List A) :
    shift q (w++z) = lin q w * shift q z + shift q w := by
  rw [shift,RealMultipliers.word_append,Function.comp_apply,affine]
  rfl

theorem der (q : Sim.Frame A) (w : List A) (x : ℂ) :
    deriv (RealMultipliers.word q.map w) x = lin q w := by
  rw [show RealMultipliers.word q.map w = fun z => lin q w * z + shift q w
    from funext (affine q w)]
  simpa only [mul_one] using (((hasDerivAt_id' x).const_mul (lin q w)).add_const (shift q w)).deriv

variable (F : OpenFamily Ω q.map)

theorem apply_read (w : List A) {x : ℂ} (hx : x ∈ Ω) :
    act (read F w) x = lin q w * x + shift q w :=
  (read_word F w hx).trans (affine q w x)

theorem read_der (w : List A) {x : ℂ} (hx : x ∈ Ω) : deriv (act (read F w)) x = lin q w := by
  have e : act (read F w) =ᶠ[𝓝 x] RealMultipliers.word q.map w :=
    (F.op.eventually_mem hx).mono fun _ hy => read_word F w hy
  exact e.deriv_eq.trans (der q w x)

theorem read_eq (w u : List A) :
    read F w = read F u ↔ lin q w = lin q u ∧ shift q w = shift q u := by
  obtain ⟨x,hx⟩ := F.conn.nonempty
  constructor
  · intro eq
    have l : lin q w = lin q u := by rw [←read_der F w hx,←read_der F u hx,eq]
    exact ⟨l,add_left_cancel (show lin q u * x + shift q w = lin q u * x + shift q u by
      rw [←l,←apply_read F w hx,eq,apply_read F u hx,l])⟩
  rintro ⟨l,r⟩
  exact act_ext.mp fun _ hy => by rw [apply_read F w hy,apply_read F u hy,l,r]

theorem size [Fintype A] {F : OpenFamily Ω q.map} (c : Core F K) (w : List A) :
    scale K (read F w) = ‖lin q w‖ := by
  obtain ⟨x,hx,h,_⟩ := c.realizes (read_mem F w)
  rw [h,slope,read_der F w (c.sub hx)]

end CutOverlaps.History.Sets.Guard
