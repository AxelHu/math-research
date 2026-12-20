import ChainSpectra.Separate
import ChainSpectra.Lifting

/-! A pointwise ordinal formula for products and maps that are
finite-to-one in each coordinate. -/

open Set Order
namespace ChainSpectra

universe u

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [T2Space Y] {K : Set X} {L : Set Y}

theorem product_split (hc : IsClosed K) (hd : IsClosed L) {d : Ordinal.{u}}
    {x : X} {y : Y} (h : (x,y) ∈ tower (K ×ˢ L) d) :
    ∃ a b, x ∈ tower K a ∧ y ∈ tower L b ∧ d ≤ nsum a b := by
  have hx : x ∈ K := (tower_subset _ _ h).1
  have hy : y ∈ L := (tower_subset _ _ h).2
  by_cases hxd : x ∈ tower K d
  · exact ⟨d,0,hxd,by simpa only [tower_zero] using hy,left_le_nsum _ _⟩
  by_cases hyd : y ∈ tower L d
  · exact ⟨0,d,by simpa only [tower_zero] using hx,hyd,right_le_nsum _ _⟩
  obtain ⟨a,_,ha⟩ := earlier hx hxd
  obtain ⟨b,_,hb⟩ := earlier hy hyd
  refine ⟨a,b,ha.1,hb.1,le_of_not_gt ?_⟩
  intro lt
  exact product_ceiling hc hd a b x y ha hb (tower_anti _ (succ_le_of_lt lt) h)

variable {Z : Type*} [TopologicalSpace Z] [T2Space Z] {f : X × Y → Z}

theorem rectangle (hc : IsCompact K) (hd : IsCompact L)
    (hf : ContinuousOn f (K ×ˢ L)) (h : Separate f K L) (d : Ordinal.{u}) (z : Z) :
    z ∈ tower (f '' (K ×ˢ L)) d ↔
      ∃ x y a b, x ∈ tower K a ∧ y ∈ tower L b ∧ d ≤ nsum a b ∧ f (x,y) = z := by
  constructor
  · intro hz
    obtain ⟨⟨x,y⟩,ht,he⟩ := lift_tower (hc.prod hd) hf d hz
    obtain ⟨a,b,hx,hy,hle⟩ := product_split hc.isClosed hd.isClosed ht
    exact ⟨x,y,a,b,hx,hy,hle,he⟩
  · rintro ⟨x,y,a,b,hx,hy,hle,rfl⟩
    exact tower_anti _ hle (separate_lower hc hd hf h a b x hx y hy)

theorem rectangle_image (hc : IsCompact K) (hd : IsCompact L)
    (hf : ContinuousOn f (K ×ˢ L)) (h : Separate f K L) (d : Ordinal.{u}) :
    tower (f '' (K ×ˢ L)) d = f '' tower (K ×ˢ L) d := by
  refine Subset.antisymm (lift_tower (hc.prod hd) hf d) ?_
  rintro _ ⟨⟨x,y⟩,ht,rfl⟩
  obtain ⟨a,b,hx,hy,hle⟩ := product_split hc.isClosed hd.isClosed ht
  exact (rectangle hc hd hf h d _).mpr ⟨x,y,a,b,hx,hy,hle,rfl⟩

end ChainSpectra
