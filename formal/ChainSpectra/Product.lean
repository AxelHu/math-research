import ChainSpectra.Rectangle
import Mathlib.Topology.Algebra.Monoid.Defs

/-! Natural sum of point ranks and the exact rank test for sumsets. -/

open Set Order
namespace ChainSpectra

universe u
variable {X Y Z : Type*}

theorem fibre_of_injective {g : X → Y} (hg : Function.Injective g) (A : Set X) :
    FiniteFibres g A := by
  intro y
  have hs : {x ∈ A | g x = y}.Subsingleton :=
    fun _ hx _ ht => hg (hx.2.trans ht.2.symm)
  exact hs.finite

theorem separate_id (K : Set X) (L : Set Y) : Separate id K L := by
  exact ⟨fun _ _ => fibre_of_injective (fun _ _ h => congrArg Prod.fst h) _,
    fun _ _ => fibre_of_injective (fun _ _ h => congrArg Prod.snd h) _⟩

theorem rank_pair [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    {K : Set X} {L : Set Y} (hc : IsCompact K) (hd : IsCompact L)
    {x : X} {y : Y} {a b : Ordinal.{u}} (hx : AtRank K x a) (hy : AtRank L y b) :
    AtRank (K ×ˢ L) (x,y) (nsum a b) := by
  have h := separate_lower hc hd continuousOn_id (separate_id K L) a b x hx.1 y hy.1
  rw [image_id] at h
  exact ⟨h,product_ceiling hc.isClosed hd.isClosed a b x y hx hy⟩

variable [AddGroup Z] [TopologicalSpace Z] [T2Space Z] [ContinuousAdd Z]

theorem sumset {A B : Set Z} (ha : IsCompact A) (hb : IsCompact B)
    (d : Ordinal.{u}) (z : Z) :
    z ∈ tower ((fun p : Z × Z => p.1+p.2) '' (A ×ˢ B)) d ↔
      ∃ x y a b, x ∈ tower A a ∧ y ∈ tower B b ∧ d ≤ nsum a b ∧ x+y = z := by
  refine rectangle ha hb (continuous_fst.add continuous_snd).continuousOn ?_ d z
  exact ⟨fun _ _ => fibre_of_injective (fun _ _ h => add_right_cancel h) _,
    fun _ _ => fibre_of_injective (fun _ _ h => add_left_cancel h) _⟩

end ChainSpectra
