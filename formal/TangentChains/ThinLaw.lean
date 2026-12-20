import TangentChains.ThinWeights
import ChainOptima.Criterion

/-! Every chain avoiding the isolated tests has weight at most
the offset. When the maximum vanishes, the spine weighs zero. -/

noncomputable section
namespace TangentChains.Comb

open ChainOptima ChainOptima.Obstruction Node SharpChain SharpChain.Sample MeasureTheory
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {R : E → ℝ}
    {h : E →ₗ[ℝ] ℝ} (b : Comb K R h) {p : E}

def law (p : E) := atomicLaw (fun x => b.weight x p)

theorem point (hp : p ∈ K) (x : Node) : atom (b.law p) x = b.weight x p :=
  atomic_point (b.nonneg hp) x

theorem real (hp : p ∈ K) (T : Finset Node) :
    (b.law p).real T = ∑ x ∈ T, b.weight x p := by
  letI : IsFiniteMeasure (b.law p) := atomic_finite (b.summable hp)
  rw [real_atoms]
  exact Finset.sum_congr rfl fun x _ => b.point hp x

theorem without_test (hp : p ∈ K) {T : Finset Node} (ht : LinearSet T)
    (hz : ∀ i, test i ∉ T) : (b.law p).real T ≤ b.offset p := by
  letI : IsFiniteMeasure (b.law p) := atomic_finite (b.summable hp)
  by_cases hl : ∃ i, leaf i ∈ T
  · obtain ⟨i,hi⟩ := hl
    have hs : T ⊆ branch i := fun _ hx => leaf_branch (ht hx hi)
    apply (measureReal_mono (μ := b.law p) (Finset.coe_subset.mpr hs)).trans
    rw [b.real hp,b.branch_sum]
    exact sub_le_self _ (mul_nonneg (r_pos i).le (b.face p hp).1)
  have hs := prefix_bound T hz (fun i hi => hl ⟨i,hi⟩)
  apply (measureReal_mono (μ := b.law p) (Finset.coe_subset.mpr hs)).trans
  rw [b.real hp]
  exact b.prefix_le hp _

theorem upper (hp : p ∈ K) {T : Finset Node} (ht : LinearSet T) :
    (b.law p).real T ≤ b.offset p + R p := by
  letI : IsFiniteMeasure (b.law p) := atomic_finite (b.summable hp)
  by_cases hz : ∃ i, test i ∈ T
  · obtain ⟨i,hi⟩ := hz
    have hs : (T : Set Node) ⊆ {test i} := fun _ hx => test_only (ht hx hi)
    have hh : (b.law p).real T ≤ atom (b.law p) (test i) := measureReal_mono hs
    rw [b.point hp] at hh
    exact hh.trans (b.legal _ hp i).2
  exact (b.without_test hp ht (fun i hi => hz ⟨i,hi⟩)).trans
    (le_add_of_nonneg_right (b.base p hp))

theorem value (hp : p ∈ K) :
    chainDistance (b.law p) = (b.law p).real Set.univ - (b.offset p + R p) := by
  letI : IsFiniteMeasure (b.law p) := atomic_finite (b.summable hp)
  refine le_antisymm ?_ (le_csInf (outside_nonempty _) ?_)
  · obtain ⟨j,hj⟩ := b.attain p hp
    have hl : LinearSet {test j} := by
      intro x y hx hy
      rw [Finset.mem_singleton.mp hx,Finset.mem_singleton.mp hy]
      exact Or.inl le_rfl
    apply (distance_le _ _ hl).trans_eq
    rw [measureReal_compl (Finset.measurableSet _),b.real hp,Finset.sum_singleton,weight,hj]
  rintro _ ⟨T,ht,rfl⟩
  rw [measureReal_compl T.measurableSet]
  exact sub_le_sub_left (b.upper hp ht) _

theorem gap (hp : p ∈ K) : ∃ e, DistanceGap (b.law p) e := by
  letI : IsFiniteMeasure (b.law p) := atomic_finite (b.summable hp)
  apply (gap_criterion _).mpr
  intro A hA
  by_cases htest : ∃ i, test i ∈ A
  · obtain ⟨i,hi⟩ := htest
    exact (Set.finite_singleton (test i)).subset fun _ hx => test_only (hA.linear.total hx hi)
  by_cases hleaf : ∃ i, leaf i ∈ A
  · obtain ⟨i,hi⟩ := hleaf
    exact (branch i).finite_toSet.subset fun _ hx => leaf_branch (hA.linear.total hx hi)
  rcases (b.base _ hp).eq_or_lt with hz|hz
  · have he := (b.face p hp).2 hz.symm
    refine (Set.finite_singleton Node.root).subset ?_
    intro x hx
    have hx' : 0 < atom (b.law p) x := hA.pos hx
    rw [b.point hp] at hx'
    cases x with
    | root => exact Set.mem_singleton _
    | spine j => simp [weight,he] at hx'
    | leaf j => exact (hleaf ⟨j,hx⟩).elim
    | test j => exact (htest ⟨j,hx⟩).elim
  have hh : (b.law p).real Aᶜ < (b.law p).real Set.univ - b.offset p := by
    rw [hA.optimal,b.value hp]
    exact sub_lt_sub_left (lt_add_of_pos_right _ hz) _
  obtain ⟨T,hT,hlt⟩ := countable_approximation _ (Set.to_countable A) hh
  have hi := prefix_bound T (fun i hx => htest ⟨i,hT hx⟩) (fun i hx => hleaf ⟨i,hT hx⟩)
  have hm := measureReal_mono (μ := b.law p) (Finset.coe_subset.mpr hi)
  rw [measureReal_compl T.measurableSet] at hlt
  rw [b.real hp (prefixSet _)] at hm
  linarith only [hm,hlt,b.prefix_le hp (T.sup depth)]

end TangentChains.Comb
