import CutOverlaps.HistoryVarWords

/-! A possible suffix need not consist of copies of the same
packet. Each later letter may change its guard and length. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Sets.Variation
open Guard Sim

variable {A : Type*} {q : Frame A} {u w : List A} {i j n : ℕ}

namespace Schedule
variable [Fintype A] (r : Schedule A) (q : Frame A) (v : AbsoluteValue ℂ ℝ)

variable {x : Index} {G H : Set Index}

def shield (x : Index) := r.pad x.1 x.2

def wrap (x : Index) (w : List A) := r.shield x ++ w ++ r.shield x

def step (x : Index) (w u : List A) (δ : ℂ) :=
  lin q (r.shield x) * ((shift q w - shift q u) + lin q w * lin q (r.shield x) * δ)

inductive Suffix (G : Set Index) : ℂ → Prop
  | nil : Suffix G 0
  | cons {x : Index} {w u : List A} {δ : ℂ}
      (ready : x ∈ G) (hw : w ∈ r.W x.2) (hu : u ∈ r.W x.2) (t : Suffix G δ) :
      Suffix G (r.step q x w u δ)

def clash (G : Set Index) (x : Index) (w u : List A) :=
  ∃ δ, r.Suffix q G δ ∧ r.step q x w u δ = 0

def gap (x : Index) (w u : List A) :=
  (shift q w - shift q u) / (lin q w * lin q (r.shield x))

theorem inside (x : Index) (w u : List A) :
    r.gap q x w u ∈ Subring.closure (data q) := by
  rw [gap,div_eq_mul_inv,mul_inv_rev]
  exact mul_mem (sub_mem (digit_sum q w) (digit_sum q u))
    (mul_mem (Guard.inverse q (r.shield x)) (Guard.inverse q w))

theorem collision (h : r.clash q G x w u) :
    ∃ δ, r.Suffix q G δ ∧ r.gap q x w u = -δ := by
  obtain ⟨δ,tail,e⟩ := h
  have hit := (mul_eq_zero.mp e).resolve_left (nonzero _ _)
  refine ⟨δ,tail,(div_eq_iff (mul_ne_zero (nonzero q _) (nonzero q _))).mpr ?_⟩
  rw [eq_neg_of_add_eq_zero_left hit,neg_mul,mul_comm]

theorem step_diff (eq : lin q w = lin q u) (x : Index) (z y : ℂ) :
    RealMultipliers.word q.map (r.wrap x w) z - RealMultipliers.word q.map (r.wrap x u) y =
      r.step q x w u (z-y) := by
  simp only [wrap,step,affine,shift_append,lin_append,eq]
  ring

variable {q r}

theorem Suffix.mono (sub : G ⊆ H) {δ : ℂ} (h : r.Suffix q G δ) :
    r.Suffix q H δ := by
  induction h with
  | nil => exact .nil
  | cons ok hw hu _ ih => exact .cons (sub ok) hw hu ih

theorem clash.mono (sub : G ⊆ H) (h : r.clash q G x w u) : r.clash q H x w u := by
  obtain ⟨δ,tail,e⟩ := h
  exact ⟨δ,tail.mono sub,e⟩

end Schedule

end CutOverlaps.History.Sets.Variation
