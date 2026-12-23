import CutOverlaps.HistoryVarExpand

/-! Quantify over all tails simultaneously. The eligible parameter
set is fixed before any finite row or any Bernoulli law is chosen. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Sets.Variation
open Guard Sim

variable {A : Type*} {q : Frame A} {u w : List A} {i j n : ℕ}

namespace Schedule
variable [Fintype A] (r : Schedule A) (q : Frame A) (v : AbsoluteValue ℂ ℝ)

variable {B : ℝ} {G H : Set Index}

theorem tail_bound (positive : 0 < B) (small : ∀ x ∈ G, r.mild q v B x)
    {δ : ℂ} (h : r.Suffix q G δ) : v δ ≤ B := by
  induction h with
  | nil => rw [map_zero]; exact positive.le
  | @cons x w u δ ready hw hu _ ih =>
    obtain ⟨l,k⟩ := small x ready w hw u hu
    rw [step,map_mul]
    refine (mul_le_mul_of_nonneg_left (v.add_le _ _) (v.nonneg _)).trans ?_
    rw [map_mul,map_mul,mul_add,←mul_assoc (v (lin q (r.shield x)))
      (v (lin q w) * v (lin q (r.shield x)))]
    have s := mul_le_mul k ih (v.nonneg _) (by norm_num)
    linarith only [l,s]

def bounded (G : Set Index) (B : ℝ) :=
  ∀ x ∈ G, ∀ w ∈ r.W x.2, ∀ u ∈ r.W x.2,
    r.clash q G x w u → v (r.gap q x w u) ≤ B

theorem active (live : ∃ a, v (q.a a) ≠ 1) (positive : 0 < B) :
    ∃ G ∈ late, r.bounded q v G B := by
  rcases r.oriented q v live with decay|grow
  · refine ⟨{x | r.mild q v B x},r.contracting q v positive decay,?_⟩
    intro x _ w _ u _ hit
    obtain ⟨δ,tail,eq⟩ := r.collision q hit
    rw [eq,v.map_neg]
    exact r.tail_bound q v positive (fun _ h => h) tail
  refine ⟨_,r.expanding q v positive grow,?_⟩
  exact fun x ok w hw u hu _ => ok w hw u hu

theorem neutral (same : ∀ a, v (q.a a) = 1) (x : Index) (w u : List A) :
    v (r.gap q x w u) = v (shift q w - shift q u) := by
  rw [gap,map_div₀,map_mul,Guard.unit v same,Guard.unit v same,mul_one,div_one]

end Schedule

end CutOverlaps.History.Sets.Variation
