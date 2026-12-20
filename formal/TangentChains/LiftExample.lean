import TangentChains.LiftSpan
import TangentChains.ProjectedFailure
import TangentChains.RankObstruction

/-! The n-form instability and the local lower bound are both
attached to the actual closed, pointed, full-dimensional cone. -/

noncomputable section
namespace TangentChains.Marked

open ChainOptima.Positive ChainOptima.Obstruction
open scoped Classical

variable {n : ℕ}

def axis (n : ℕ) : Space n := (1,0,0)

def realizable (k : Fin n) : Set (Space n) :=
  {p | ∃ q ∈ lifted k, ∃ t : ℝ, p = q + t • axis n}

theorem realizable_iff (k : Fin n) (p : Space n) :
    p ∈ realizable k ↔ ∃ a : ℝ, (a,p.2) ∈ lifted k := by
  constructor
  · rintro ⟨q,hq,t,rfl⟩
    refine ⟨q.1,?_⟩
    change (q.1,q.2 + t • (0 : ℝ × Vec n)) ∈ lifted k
    rwa [smul_zero,add_zero,Prod.mk.eta]
  rintro ⟨a,ha⟩
  refine ⟨(a,p.2),ha,p.1-a,?_⟩
  apply Prod.ext
  · simp [axis]
  simp [axis]

theorem realized_section (k : Fin n) (a : ℝ) (y : Vec n) :
    (a,1,y) ∈ realizable k ↔ y ∈ body n ∧ y ≠ mark := by
  rw [realizable_iff]
  constructor
  · rintro ⟨a',b,hb,_,_,_,hd,hy⟩
    change y = (1:ℝ) • position b at hy
    rw [one_smul] at hy
    refine ⟨hy.symm ▸ position_mem hb,?_⟩
    intro he
    rw [marked_defect hb (hy.symm.trans he),mul_zero] at hd
    exact one_pos.not_ge hd
  rintro ⟨hy,hne⟩
  obtain ⟨a',_,h⟩ := normal_lift k hy hne
  exact ⟨a',h⟩

theorem marked_missing (k : Fin n) (a : ℝ) : (a,1,mark) ∉ realizable k :=
  fun h => ((realized_section k a mark).mp h).2 rfl

theorem actual_rank {ι : Type*} [Fintype ι] (k : Fin n) (a : ℝ)
    (F : ι → Space n →ₗ[ℝ] ℝ) {h : Space n →ₗ[ℝ] ℝ}
    (ha : ∀ p ∈ realizable k, (∀ i, F i p ≤ 0) → h p = 0)
    (hf : ∀ i, F i (a,1,mark) ≤ 0) (hz : h (a,1,mark) ≠ 0) :
    n ≤ Fintype.card ι := by
  refine marked_rank_obstruction F (transverse n) ?_ ha hf hz
  intro y hy hne
  have he : ((a,1,mark) : Space n) + transverse n (y - mark) = (a,1,y) := by
    simp [transverse]
  rw [he]
  exact (realized_section k a y).mpr ⟨hy,hne⟩

theorem lifted_unstable (k : Fin n) (hn : 2 ≤ n) : ¬StableFor (lifted k) (Fin n) :=
  (lift_image k).test_failure hn (full_span k)

theorem lifted_example (k : Fin n) (hn : 2 ≤ n) :
    ∃ (C : Family (Space n) Node) (g : Fin n → Space n →ₗ[ℝ] ℝ), C.cone = lifted k ∧
      Function.Injective (fun p => fun x => C.mass {x} p) ∧ Set.InjOn C.law (lifted k) ∧
      C.formula g ∧ ¬C.boundedCores C.cone ∧ ¬BoundedSizes C :=
  (lift_image k).example_model hn (cone_hyp k) (full_span k)

end TangentChains.Marked
