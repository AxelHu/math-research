module

public import PriceHull.Zoom

/-!
# Passing CN to the rescaled metric quotient

The squared-distance inequality in the original space suffices. Joins of
representatives supply all the interpolation points needed in the limit.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Hull
open Set Filter Topology

variable {X : Type} [MetricSpace X] (C : CN X) {o : X}

theorem controlled_mix {p q : ℝ → X} (hp : Controlled o p) (hq : Controlled o q)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Controlled o (fun t => C.join (p t) (q t) s) := by
  obtain ⟨a,ha⟩ := pair_control hp hq
  obtain ⟨b,hb⟩ := hp
  refine ⟨s*a+b, ?_⟩
  filter_upwards [ha,hb] with t h₁ h₂
  apply (dist_triangle _ (p t) _).trans
  rw [C.start _ _ hs, add_mul, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ hs.1) h₂

def zoomPath (u v : Zoom o) (s t : ℝ) :=
  C.join ((representative u).path t) ((representative v).path t) s

def zoomJoin (u v : Zoom o) (s : ℝ) := zoomPoint o (zoomPath C u v s)

theorem zoom_join_speed (u v : Zoom o) {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ Icc (0 : ℝ) 1) :
    dist (zoomJoin C u v s) (zoomJoin C u v r) = |s-r| * dist u v := by
  have h := zoom_limit (controlled_mix C (representative u).bound (representative v).bound hs)
    (controlled_mix C (representative u).bound (representative v).bound hr)
  apply tendsto_nhds_unique h
  simpa only [C.speed _ _ _ _ hs hr, mul_div_assoc] using
    (repr_limit u v).const_mul |s-r|

theorem zoom_join_upper (u v w : Zoom o) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    dist (zoomJoin C u v s) w ^ 2 ≤
      (1-s) * dist u w ^ 2 + s * dist v w ^ 2 - s * (1-s) * dist u v ^ 2 := by
  have h := zoom_limit (controlled_mix C (representative u).bound (representative v).bound hs)
    (representative w).bound
  rw [zoom_repr] at h
  have h' := (((repr_limit u w).pow 2 |>.const_mul (1-s)).add
    ((repr_limit v w).pow 2 |>.const_mul s)).sub
      ((repr_limit u v).pow 2 |>.const_mul (s*(1-s)))
  apply le_of_tendsto_of_tendsto (h.pow 2) h'
  filter_upwards [zoom_pos] with t ht
  simp only [div_pow, ← mul_div_assoc, ← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (C.upper _ _ _ s hs) (sq_nonneg _)

def zoomCN (o : X) : CN (Zoom o) where
  join := zoomJoin C
  zero u v := by unfold zoomJoin zoomPath; simp [C.zero, zoom_repr]
  one u v := by unfold zoomJoin zoomPath; simp [C.one, zoom_repr]
  speed _ _ _ _ hs hr := zoom_join_speed C _ _ hs hr
  upper _ _ _ _ hs := zoom_join_upper C _ _ _ hs

def pointedTangent (o : X) : Tangent o (Zoom o) where
  cn := zoomCN C o
  along := zoomFilter
  proper := inferInstance
  near := zoom_near
  point := zoomPoint o
  distance _ _ hp hq := zoom_limit hp hq

end PhasePrices.Hull
