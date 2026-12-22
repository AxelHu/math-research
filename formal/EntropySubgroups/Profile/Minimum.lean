import EntropySubgroups.Section.Construction
import Mathlib.Analysis.Convex.Jensen

/-!
# The finite-group minimum and the nearest subgroup size

The entropy constraints are lower bounds. They cut closed subsets out of
the probability simplex, including its boundary. Both the minimum output
entropy and the minimum log-size distance are attained.
-/

noncomputable section

open Finset Real
open EntropySubgroups.Section

namespace EntropySubgroups.Profile

/-- The minimum sum entropy under two input entropy lower bounds. -/
def minimum (G : Type*) [AddCommGroup G] [Fintype G] (u v : ℝ) : ℝ :=
  sInf {t | ∃ X Y : G → ℝ, IsLaw X ∧ IsLaw Y ∧ u ≤ H X ∧ v ≤ H Y ∧ Hsum X Y = t}

/-- Distance from a real entropy level to the logarithms of subgroup orders. -/
def sep (G : Type*) [AddCommGroup G] [Fintype G] (u : ℝ) : ℝ :=
  sInf {r | ∃ V : AddSubgroup G, |u - log (Nat.card V)| = r}

variable {G : Type*} [AddCommGroup G] [Fintype G] {u v : ℝ}

private theorem H_as_sum {α : Type*} [Fintype α] (X : α → ℝ) :
    H X = ∑ x, negMulLog (X x) := by
  simp only [H, Real.negMulLog_eq_neg, mul_neg]

/-- Continuity holds through vanishing masses. -/
theorem continuous_H {α : Type*} [Fintype α] : Continuous (H (α := α)) := by
  rw [show H (α := α) = fun X => ∑ x, negMulLog (X x) from funext H_as_sum]
  exact continuous_finset_sum _ fun x _ => Real.continuous_negMulLog.comp (continuous_apply x)

theorem continuous_Hsum :
    Continuous (fun q : (G → ℝ) × (G → ℝ) => Hsum q.1 q.2) := by
  have hc : Continuous (fun q : (G → ℝ) × (G → ℝ) => conv q.1 q.2) := by
    refine continuous_pi fun z => continuous_finset_sum _ fun x _ => ?_
    exact ((continuous_apply x).comp continuous_fst).mul
      ((continuous_apply (z-x)).comp continuous_snd)
  exact continuous_H.comp hc

private theorem compact_inputs (α : Type*) [Fintype α] (u : ℝ) :
    IsCompact {X : α → ℝ | IsLaw X ∧ u ≤ H X} := by
  have he : {X : α → ℝ | IsLaw X ∧ u ≤ H X} =
      Set.Icc (0 : α → ℝ) 1 ∩ ({X | ∑ x, X x = 1} ∩ {X | u ≤ H X}) := by
    ext X
    constructor
    · rintro ⟨hx, hu⟩
      refine ⟨⟨hx.1, ?_⟩, hx.2, hu⟩
      intro x
      exact (single_le_sum (fun i _ => hx.1 i) (mem_univ x)).trans_eq hx.2
    · rintro ⟨⟨hx, _⟩, hs, hu⟩
      exact ⟨⟨hx, hs⟩, hu⟩
  rw [he]
  have hs : Continuous (fun X : α → ℝ => ∑ x, X x) :=
    continuous_finset_sum _ fun x _ => continuous_apply x
  exact isCompact_Icc.inter_right ((isClosed_eq hs continuous_const).inter
    (isClosed_le continuous_const continuous_H))

private theorem compact_outputs (G : Type*) [AddCommGroup G] [Fintype G] (u v : ℝ) :
    IsCompact {t | ∃ X Y : G → ℝ, IsLaw X ∧ IsLaw Y ∧ u ≤ H X ∧ v ≤ H Y ∧ Hsum X Y = t} := by
  let F := fun q : (G → ℝ) × (G → ℝ) => Hsum q.1 q.2
  have he : {t | ∃ X Y : G → ℝ, IsLaw X ∧ IsLaw Y ∧ u ≤ H X ∧ v ≤ H Y ∧ Hsum X Y = t} =
      F '' ({X | IsLaw X ∧ u ≤ H X} ×ˢ {Y | IsLaw Y ∧ v ≤ H Y}) := by
    ext t
    constructor
    · rintro ⟨X, Y, hx, hy, hu, hv, he⟩
      exact ⟨(X, Y), ⟨⟨hx, hu⟩, hy, hv⟩, he⟩
    · rintro ⟨⟨X, Y⟩, ⟨⟨hx, hu⟩, hy, hv⟩, he⟩
      exact ⟨X, Y, hx, hy, hu, hv, he⟩
  rw [he]
  exact ((compact_inputs G u).prod (compact_inputs G v)).image continuous_Hsum

/-- Each feasible pair is an upper bound on the profile. -/
theorem minimum_le {X Y : G → ℝ} (hx : IsLaw X) (hy : IsLaw Y)
    (hu : u ≤ H X) (hv : v ≤ H Y) : minimum G u v ≤ Hsum X Y :=
  csInf_le (compact_outputs G u v).bddBelow ⟨X, Y, hx, hy, hu, hv, rfl⟩

/-- The uniform law on the whole group is feasible, including at both endpoints. -/
theorem minimum_attained (G : Type*) [AddCommGroup G] [Fintype G]
    {u v : ℝ} (hu : u ≤ log (Nat.card G)) (hv : v ≤ log (Nat.card G)) :
    ∃ X Y : G → ℝ, IsLaw X ∧ IsLaw Y ∧ u ≤ H X ∧ v ≤ H Y ∧ Hsum X Y = minimum G u v := by
  apply (compact_outputs G u v).sInf_mem
  let X := uniform (⊤ : AddSubgroup G)
  have hx : IsLaw X := uniform_law _
  have he : H X = log (Nat.card G) := by
    unfold X
    rw [H_uniform, AddSubgroup.card_top]
  exact ⟨Hsum X X, X, X, hx, hx, hu.trans_eq he.symm, hv.trans_eq he.symm, rfl⟩

theorem minimum_comm (G : Type*) [AddCommGroup G] [Fintype G] (u v : ℝ) :
    minimum G u v = minimum G v u := by
  unfold minimum
  congr 1
  ext t
  constructor <;> rintro ⟨X, Y, hx, hy, hu, hv, he⟩ <;>
    exact ⟨Y, X, hy, hx, hv, hu, by rw [Hsum, conv_comm]; exact he⟩

/-- Concavity on the closed half-line controls each output atom, even if
one of the original laws vanishes there. -/
theorem right_le_Hsum {X Y : G → ℝ} (hx : IsLaw X) (hy : IsLaw Y) :
    H Y ≤ Hsum X Y := by
  have hj (z : G) :
      (∑ x, X x * negMulLog (Y (z-x))) ≤ negMulLog (conv X Y z) := by
    simpa only [smul_eq_mul, conv] using Real.concaveOn_negMulLog.le_map_sum
      (w := X) (p := fun x => Y (z-x)) (fun i _ => hx.1 i) hx.2 (fun i _ => hy.1 _)
  have ht (x : G) : (∑ z, negMulLog (Y (z-x))) = ∑ z, negMulLog (Y z) :=
    Equiv.sum_comp (Equiv.subRight x) (fun z => negMulLog (Y z))
  rw [Hsum, H_as_sum, H_as_sum]
  apply le_trans _ (sum_le_sum (fun z _ => hj z))
  rw [sum_comm]
  simp only [← mul_sum, ht, ← sum_mul, hx.2, one_mul, le_refl]

theorem max_le_minimum (G : Type*) [AddCommGroup G] [Fintype G]
    {u v : ℝ} (hu : u ≤ log (Nat.card G)) (hv : v ≤ log (Nat.card G)) :
    max u v ≤ minimum G u v := by
  obtain ⟨X, Y, hx, hy, hu', hv', he⟩ := minimum_attained G hu hv
  rw [← he]
  refine max_le (hu'.trans ?_) (hv'.trans (right_le_Hsum hx hy))
  rw [Hsum, conv_comm]
  exact right_le_Hsum hy hx

theorem sep_le (V : AddSubgroup G) (u : ℝ) : sep G u ≤ |u - log (Nat.card V)| := by
  unfold sep
  refine csInf_le ?_ ⟨V, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨W, rfl⟩
  exact abs_nonneg _

theorem sep_attained (G : Type*) [AddCommGroup G] [Fintype G] (u : ℝ) :
    ∃ V : AddSubgroup G, |u - log (Nat.card V)| = sep G u := by
  classical
  letI : Finite (AddSubgroup G) :=
    Finite.of_injective (fun V : AddSubgroup G => (V : Set G)) SetLike.coe_injective
  let f := fun V : AddSubgroup G => |u - log (Nat.card V)|
  exact (Set.finite_range f).isCompact.sInf_mem (Set.range_nonempty f)

theorem sep_nonneg (G : Type*) [AddCommGroup G] [Fintype G] (u : ℝ) :
    0 ≤ sep G u := by
  obtain ⟨V, he⟩ := sep_attained G u
  rw [← he]
  exact abs_nonneg _

end EntropySubgroups.Profile
