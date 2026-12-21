import KleinCorrelations.Removal
import Mathlib.Tactic.Tauto

/-!
# A common quotient for two disjoint pairs

Pairwise generation already implies simultaneous surjectivity for
the two component quotients. Hence the third-term inclusion needs
only the individual kernel conditions at the four players.
-/

namespace KleinCorrelations

open scoped commutatorElement
open Subgroup

variable {I : Type*} {F : I → Type*} [∀ i, Group (F i)]
variable {H : Subgroup (∀ i, F i)} [Subdirect H] {i j k l : I}

/-- The quotient attached to one oriented pair. -/
def component (H : Subgroup (∀ i, F i)) [Subdirect H] (i j : I) :
    (∀ i, F i) →* F i ⧸ pairKernel H i j :=
  (QuotientGroup.mk' (pairKernel H i j)).comp (Pi.evalMonoidHom F i)

lemma component_one {x : ∀ i, F i} :
    component H i j x = 1 ↔ x i ∈ pairKernel H i j :=
  QuotientGroup.eq_one_iff _

omit [Subdirect H] in
lemma paired_mem {x : ∀ i, F i} (hx : x ∈ H) (h : x i ∈ pairKernel H i j) :
    x j ∈ pairKernel H j i := by
  obtain ⟨y, ⟨hy, hyj⟩, hyi⟩ := h
  change y j = 1 at hyj
  change y i = x i at hyi
  refine ⟨y⁻¹ * x, ⟨H.mul_mem (H.inv_mem hy) hx, ?_⟩, ?_⟩
  · change (y i)⁻¹ * x i = 1
    rw [hyi, inv_mul_cancel]
  · change (y j)⁻¹ * x j = x j
    rw [hyj, inv_one, one_mul]

private lemma independent (join : pairKernel H i j ⊔ pairKernel H i k = ⊤)
    (a : F i ⧸ pairKernel H i j) :
    ∃ x ∈ H, component H i j x = a ∧ x k = 1 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ a
  obtain ⟨n, hn, m, hm, rfl⟩ := mem_sup_of_normal_left.mp (join.ge (mem_top g))
  obtain ⟨x, ⟨hx, hxk⟩, rfl⟩ := hm
  refine ⟨x, hx, ?_, hxk⟩
  rw [map_mul, QuotientGroup.mk'_apply _ n, (QuotientGroup.eq_one_iff _).mpr hn, one_mul]
  rfl

/-- Any two component labels can be prescribed independently. -/
theorem paired_onto (h : pairKernel H i j ⊔ pairKernel H i k = ⊤)
    (h' : pairKernel H k l ⊔ pairKernel H k i = ⊤) :
    H.map ((component H i j).prod (component H k l)) = ⊤ := by
  apply top_unique
  rintro ⟨a,b⟩ _
  obtain ⟨x, hx, ha, hxk⟩ := independent h a
  obtain ⟨y, hy, hb, hyi⟩ := independent h' b
  have hx' : component H k l x = 1 := component_one.mpr (by rw [hxk]; exact one_mem _)
  have hy' : component H i j y = 1 := component_one.mpr (by rw [hyi]; exact one_mem _)
  refine ⟨x*y, H.mul_mem hx hy, ?_⟩
  rw [MonoidHom.prod_apply, map_mul, map_mul, ha, hb, hx', hy', mul_one, one_mul]

/-- The four players are paired as (i,j), (k,l). The only quotients
allowed to be noncyclic are those inside these pairs. -/
theorem four_player_removal [Finite I] [DecidableEq I]
    (cover : ∀ t, t = i ∨ t = j ∨ t = k ∨ t = l)
    (hi : PairConditions H i j k l) (hj : PairConditions H j i k l)
    (hk : PairConditions H k l i j) (hl : PairConditions H l k i j) :
    H ⊓ Subgroup.pi Set.univ (fun t => third (⊤ : Subgroup (F t))) ≤ ⁅H,H⁆ := by
  let p := (component H i j).prod (component H k l)
  have left (x : ∀ t, F t) (hx : p x = 1) : x i ∈ pairKernel H i j :=
    component_one.mp (congrArg Prod.fst hx)
  have right (x : ∀ t, F t) (hx : p x = 1) : x k ∈ pairKernel H k l :=
    component_one.mp (congrArg Prod.snd hx)
  apply remove_third (paired_onto hi.jk hk.jk)
  intro t
  apply Classical.choice
  rcases cover t with rfl | rfl | rfl | rfl
  · exact ⟨⟨_, _, _, cover, hi, fun x _ hx => left x hx⟩⟩
  · exact ⟨⟨_, _, _, fun s => by specialize cover s; tauto, hj,
      fun x hx he => paired_mem hx (left x he)⟩⟩
  · exact ⟨⟨_, _, _, fun s => by specialize cover s; tauto, hk, fun x _ hx => right x hx⟩⟩
  · exact ⟨⟨_, _, _, fun s => by specialize cover s; tauto, hl,
      fun x hx he => paired_mem hx (right x he)⟩⟩

end KleinCorrelations
