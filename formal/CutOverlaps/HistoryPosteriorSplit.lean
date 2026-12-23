import CutOverlaps.HistoryPosteriorShort

/-! A split coarse fiber contains a fine label of conditional mass
at most one half. Its contribution is at least its atom weight in bits. -/

noncomputable section
open Finset Real DistinctPressure.CollisionSum
open scoped Classical
namespace CutOverlaps.History.Posterior
open Components

variable {X C V G Z I A : Type*} [Fintype X] [Fintype G]
    {p : X → ℝ} {q : G → ℝ} {c : X → C} {z : G → X → Z}

open DistinctPressure

variable (hp : ∀ x, 0 < p x)
include hp

theorem below (c : X → C) (v : X → V)
    (he : ∀ a b, v a = v b → c a = c b) (i : X) :
    mass p v i ≤ mass p c i :=
  sum_le_sum_of_subset_of_nonneg (fun j hj =>
    mem_filter.mpr ⟨mem_univ j,he _ _ (mem_filter.mp hj).2⟩)
    (fun j _ _ => (hp j).le)

theorem disjoint_mass (c : X → C) (u : X → V)
    (he : ∀ a b, u a = u b → c a = c b)
    {x y : X} (same : c y = c x) (ne : u x ≠ u y) :
    mass p u x + mass p u y ≤ mass p c x := by
  let F := fun i => univ.filter (fun j => u j = u i)
  have disj : Disjoint (F x) (F y) := by
    refine disjoint_left.mpr ?_
    intro j a b
    exact ne ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  have sub : F x ∪ F y ⊆ univ.filter (fun j => c j = c x) := by
    intro j h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp h with a|b
    · exact he _ _ (mem_filter.mp a).2
    · exact (he _ _ (mem_filter.mp b).2).trans same
  change (∑ j ∈ F x, p j) + (∑ j ∈ F y, p j) ≤ _
  rw [←sum_union disj]
  exact sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => (hp j).le)

theorem halves (c : X → C) (v : X → V) {x y : X} (same : c y = c x)
    (ne : v x ≠ v y) :
    ∃ i, 2*mass p (fun j => (c j,v j)) i ≤ mass p c i := by
  let u := fun j => (c j,v j)
  have sum := disjoint_mass hp c u (fun _ _ h => congrArg Prod.fst h)
    same (fun h => ne (congrArg Prod.snd h))
  have equal : mass p c y = mass p c x := by simp only [mass,same]
  by_cases h : 2*mass p u x ≤ mass p c x
  · exact ⟨x,h⟩
  refine ⟨y,?_⟩
  change 2*mass p u y ≤ _
  linarith only [h,sum,equal]

theorem split_cost (c : X → C) (v : X → V) {x y : X} (same : c y = c x)
    (ne : v x ≠ v y) {t : ℝ} (floor : ∀ i, t ≤ p i) :
    t ≤ conditional p c v := by
  let u := fun i => (c i,v i)
  let fee := fun i => p i * (log (mass p c i) - log (mass p u i))
  have nn (i : X) : 0 ≤ fee i := by
    refine mul_nonneg (hp i).le (sub_nonneg.mpr (log_le_log (mass_pos hp u i) ?_))
    exact below hp c u (fun _ _ h => congrArg Prod.fst h) i
  have eq : conditional p c v = (∑ i, fee i)/log 2 := by
    simp only [conditional,entropy,fee,u,mul_sub,sum_sub_distrib]
    ring
  obtain ⟨i,h⟩ := halves hp c v same ne
  have pay := log_le_log (mul_pos (by norm_num : (0:ℝ)<2) (mass_pos hp u i)) h
  rw [log_mul (by norm_num) (mass_pos hp u i).ne'] at pay
  rw [eq,le_div_iff₀ log_two]
  refine le_trans ?_ (single_le_sum (fun i _ => nn i) (mem_univ i))
  exact (mul_le_mul_of_nonneg_right (floor i) log_two.le).trans
    (mul_le_mul_of_nonneg_left (by linarith only [pay]) (hp i).le)

end CutOverlaps.History.Posterior
