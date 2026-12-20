import TangentChains.ThinModel

/-! Every optimal positive core is empty or a singleton. The fixed
finite set of its possible points is an antichain. -/

noncomputable section
namespace TangentChains.Comb

open ChainOptima ChainOptima.Positive ChainOptima.Obstruction Node
open SharpChain SharpChain.Sample MeasureTheory
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {R : E → ℝ}
    {h : E →ₗ[ℝ] ℝ} (b : Comb K R h) (hc : ConeHyp K) (hk : Submodule.span ℝ K = ⊤)

def winners := insert Node.root (b.finite.toFinset.image test)

theorem winners_anti {x y : Node} (hx : x ∈ b.winners) (hy : y ∈ b.winners)
    (hxy : x ≤ y ∨ y ≤ x) : x = y := by
  rcases Finset.mem_insert.mp hx with hx|hx
  · subst x
    rcases Finset.mem_insert.mp hy with hy|hy
    · exact hy.symm
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact test_only hxy
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact (test_only hxy.symm).symm

theorem winner_support {p : E} (hp : p ∈ K) {T : Finset Node} (ht : BestChain (b.law p) T) :
    positiveCore (atom (b.law p)) T ⊆ b.winners := by
  letI : IsFiniteMeasure (b.law p) := atomic_finite (b.summable hp)
  intro x hx
  obtain ⟨hx,hpos⟩ := Finset.mem_filter.mp hx
  rw [b.point hp] at hpos
  by_cases he : ∃ i, test i ∈ T
  · obtain ⟨i,hi⟩ := he
    have hx' := test_only (ht.1 hx hi)
    subst x
    have hh : b.isolated i ≠ 0 := by
      intro h0
      rw [weight,h0,LinearMap.zero_apply] at hpos
      exact hpos.false
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (b.finite.mem_toFinset.mpr hh))
  have hu := b.without_test hp ht.1 fun i hi => he ⟨i,hi⟩
  have hn := ht.2
  rw [b.value hp,measureReal_compl T.measurableSet] at hn
  have hz : R p = 0 := le_antisymm (by linarith only [hu,hn]) (b.base _ hp)
  have hh := (b.face p hp).2 hz
  cases x with
  | root => exact Finset.mem_insert_self _ _
  | spine i => simp [weight,hh] at hpos
  | leaf i => exact hpos.false.elim
  | test i => exact (he ⟨i,hx⟩).elim

theorem card_one {p : E} (hp : p ∈ K) {T : Finset Node} (ht : BestChain (b.law p) T) :
    (positiveCore (atom (b.law p)) T).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact b.winners_anti (b.winner_support hp ht hx) (b.winner_support hp ht hy)
    (ht.1 (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1)

theorem covered : (b.model hc hk).boundedCores (b.model hc hk).cone :=
  ⟨b.winners,fun _ hp _ ht => b.winner_support hp ht⟩

end TangentChains.Comb
