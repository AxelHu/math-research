import CutOverlaps.HistoryPosteriorCode
import CutOverlaps.HistoryPosteriorLower
import CutOverlaps.HistoryPosteriorUpper

/-! The posterior lemma and a general entropy inequality. The latter
uses two independent costs, one for collisions and one for coding. -/

noncomputable section
open Finset Real DistinctPressure.CollisionSum
open scoped Classical
namespace CutOverlaps.History.Posterior
open Components

variable {X C V G Z I A : Type*} [Fintype X] [Fintype G]
    {p : X → ℝ} {q : G → ℝ} {c : X → C} {z : G → X → Z}


variable (hp : ∀ x, 0 < p x) (hq : ∀ g, 0 ≤ q g)
    (one : ∑ x, p x = 1) (unit : ∑ g, q g = 1)

include hp hq one unit

theorem posterior {d : X → X → ℝ}
    (bound : ∀ x y, c y = c x → collision q z x y ≤ tolerance (d x y)) :
    mean p q (withCoarse c z) (fun _ x y => d x y) ≤ information p q (withCoarse c z) ∧
      information p q (withCoarse c z) ≤ reported p q c z := by
  refine ⟨lower hp hq one unit ?_,upper hp hq one unit c z⟩
  intro x y
  change collision q (fun g u => (c u,z g u)) x y ≤ _
  rw [collision_with_coarse]
  split
  · exact bound _ _ ‹_›
  · exact (tolerance_pos _).le

variable [Fintype C] [Fintype V]

theorem encode (c : X → C) (z : G → X → Z) (v : X → V) (d : X → X → ℝ)
    {K : V → V → ℝ} {B : ℝ} (nn : ∀ i j, 0 ≤ K i j)
    (pay : ∀ x y, c y = c x → tolerance (d x y) ≤ K (v x) (v y))
    (bound : ∀ j, ∑ i, K i j ≤ B) (pos : 0 < B) :
    conditional p c v ≤ reported p q c z +
      mean p q (withCoarse c z) (fun _ x y => d x y) + log B / log 2 := by
  let K' := fun i j : C × V => if j.1 = i.1 then K i.2 j.2 else 0
  have columns (j : C × V) : ∑ i, K' i j ≤ B := by
    rw [Fintype.sum_prod_type,sum_comm]
    simpa only [K',sum_ite_eq,if_pos,mem_univ] using bound j.2
  have le := code hp hq one unit (withCoarse c z) (fun x => (c x,v x)) d
    (K := K') (fun g x y h => by
      have same : c y = c x := congrArg Prod.fst h
      simpa only [K',if_pos same] using pay x y same)
    (fun _ _ => ite_nonneg (nn _ _) le_rfl) columns pos
  rw [mean_sub,mean_sub,constant hp one unit,mean_mul,log_labels hp unit] at le
  rw [add_comm _ (log B / log 2),←sub_le_iff_le_add,le_div_iff₀ log_two]
  linarith only [le]

end CutOverlaps.History.Posterior
