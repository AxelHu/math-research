import TangentChains.ThinLaw
import TangentChains.MeasureMargin

/-! An injective finite-measure model with a prescribed value formula.
The isolated tests already distinguish the parameter vectors. -/

noncomputable section
namespace TangentChains.Comb

open ChainOptima ChainOptima.Positive ChainOptima.Obstruction Node
open SharpChain SharpChain.Sample MeasureTheory
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {R : E → ℝ}
    {h : E →ₗ[ℝ] ℝ} (b : Comb K R h) (hc : ConeHyp K) (hk : Submodule.span ℝ K = ⊤)

def model (b : Comb K R h) (hc : ConeHyp K) (hk : Submodule.span ℝ K = ⊤) : Family E Node where
  cone := K
  zero := hc.zero
  add := fun hp hq => hc.add hp hq
  scale := fun hs hp => hc.scale hs hp
  law := b.law
  finite p := atomic_finite (summable_span hk (fun _ hp => b.summable hp) p)
  mass := linearMass b.weight (summable_span hk (fun _ hp => b.summable hp))
  eval hp := linearMass_eval b.weight _ (b.nonneg hp)
  gap hp := b.gap hp

theorem singleton (p : E) (x : Node) :
    (b.model hc hk).mass {x} p = b.weight x p := by
  change (∑' y, ({x} : Set Node).indicator (fun z => b.weight z p) y) = b.weight x p
  rw [tsum_eq_single x]
  · exact Set.indicator_of_mem (Set.mem_singleton x) _
  intro y hy
  simp [hy]

theorem injective :
    Function.Injective (fun p : E => fun x : Node => (b.model hc hk).mass {x} p) := by
  intro p q hpq
  apply b.separate
  intro j
  change b.weight (test j) p = b.weight (test j) q
  rw [← b.singleton hc hk,← b.singleton hc hk]
  exact congrFun hpq _

include hc hk in
theorem injective_law : Set.InjOn b.law K := by
  intro p hp q hq he
  apply b.injective hc hk
  funext x
  change (b.model hc hk).mass {x} p = (b.model hc hk).mass {x} q
  rw [b.singleton,b.singleton,← b.point hp,← b.point hq,he]

theorem model_formula {F : ι → E →ₗ[ℝ] ℝ} (hm : MaximumOn K F R) :
    (b.model hc hk).formula
      (fun i => (b.model hc hk).mass Set.univ - (b.offset + F i)) := by
  let C := b.model hc hk
  have he (p : E) (hp : p ∈ K) : C.value p = C.mass Set.univ p - (b.offset p + R p) := by
    rw [C.eval hp]
    exact b.value hp
  constructor
  · intro i p hp
    rw [he _ hp,LinearMap.sub_apply,LinearMap.add_apply]
    exact sub_le_sub_left (add_le_add le_rfl ((hm p hp).1 i)) _
  intro p hp
  obtain ⟨i,hi⟩ := (hm p hp).2
  exact ⟨i,by rw [he _ hp,LinearMap.sub_apply,LinearMap.add_apply,hi]⟩

end TangentChains.Comb
