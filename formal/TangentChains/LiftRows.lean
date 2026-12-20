import TangentChains.MarkedRigidity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Maps.Proper.Basic

/-! For the second-order cone lift, use one extra coordinate in the
last ball. Normalized rows lie in a fixed compact set. -/

noncomputable section
namespace TangentChains.Marked

open scoped Classical

abbrev Rows (n : ℕ) := (Fin n → Vec n) × ℝ

variable {n : ℕ}

def rows (k : Fin n) : Set (Rows n) :=
  {b | (∀ i, InLayer i (b.1 i)) ∧ sq (b.1 k) + b.2^2 ≤ 1}

def position (b : Rows n) (j : Fin n) : ℝ := center j + ∑ i, b.1 i j

def defect (b : Rows n) : ℝ := b.2 + ∑ i, (1 - orientation i * b.1 i i)

theorem sq_continuous (n : ℕ) : Continuous (sq : Vec n → ℝ) :=
  continuous_finset_sum _ fun j _ => (continuous_apply j).pow 2

theorem position_continuous (n : ℕ) : Continuous (position : Rows n → Vec n) :=
  continuous_pi fun j => continuous_const.add (continuous_finset_sum _ fun i _ =>
    (continuous_apply j).comp ((continuous_apply i).comp continuous_fst))

theorem defect_continuous (n : ℕ) : Continuous (defect : Rows n → ℝ) :=
  continuous_snd.add (continuous_finset_sum _ fun i _ => continuous_const.sub
    (continuous_const.mul ((continuous_apply i).comp ((continuous_apply i).comp continuous_fst))))

theorem compact_layer (i : Fin n) : IsCompact {z : Vec n | InLayer i z} := by
  have hc : IsClosed {z : Vec n | ∀ j, i < j → z j = 0} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply j) continuous_const
  refine (isCompact_closedBall (0 : Vec n) 1).of_isClosed_subset
    ((isClosed_le (sq_continuous _) continuous_const).inter hc) ?_
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  rw [Real.norm_eq_abs,← sq_le_one_iff_abs_le_one]
  exact (Finset.single_le_sum (f := fun l => (z l)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans hz.1

theorem compact_rows (k : Fin n) : IsCompact (rows k) := by
  let D := {z : Fin n → Vec n | ∀ i, InLayer i (z i)}
  have hd : IsCompact D := isCompact_pi_infinite (s := fun i => {z : Vec n | InLayer i z})
    compact_layer
  have he : rows k = (D ×ˢ Set.Icc (-1 : ℝ) 1) ∩
      {b : Rows n | sq (b.1 k) + b.2^2 ≤ 1} := by
    ext b
    constructor
    · rintro ⟨h₁,h₂⟩
      have hn : 0 ≤ sq (b.1 k) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hb : |b.2| ≤ 1 := (sq_le_one_iff_abs_le_one b.2).mp (by linarith only [h₂,hn])
      exact ⟨⟨h₁,abs_le.mp hb⟩,h₂⟩
    exact fun h => ⟨h.1.1,h.2⟩
  rw [he]
  exact (hd.prod isCompact_Icc).inter_right (isClosed_le
    (((sq_continuous n).comp ((continuous_apply k).comp continuous_fst)).add
      (continuous_snd.pow 2)) continuous_const)

end TangentChains.Marked
