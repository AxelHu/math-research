module
public import CommutingLifts.CollisionsSections

/-!
# One-piece restrictions exactly characterize the separated space
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Restrictions Cumulants.ColorTable Cumulants.Blocks
open MvPolynomial Matrix Equiv Finset
open scoped Classical

namespace Split

variable {K T V C L : Type*} [LinearOrder T] [LinearOrder V] [LinearOrder C]
    [LinearOrder L] [Fintype T] [Fintype V] [Fintype C] [Fintype L]
    [Field K]
    (g : Grid V C T) {s : ℕ} (p : T → Prop)

attribute [local instance high] regionEq


open Bridge

def site {A : Type*} (a x : A) := x = a

omit [Fintype T] [Fintype V] [Fintype C] [Fintype L] [LinearOrder L] in
theorem unaffected {i j : T} (h : j ≠ i) (w : Word V L)
    (x : Word (g.Region (site i)) L) :
    cut g (site j) (paste g (site i) x (cut g (Outside (site i)) w)) = cut g (site j) w := by
  apply Subtype.ext
  apply congrArg toLex
  funext v
  have hv : ¬ site i (g.tag v.val) := fun e => h ((show g.tag v.val = j from v.property).symm.trans e)
  exact combine_out (side g (site i)) (raw x) (raw (cut g (Outside (site i)) w)) ⟨v.val,hv⟩

def legalAt (w : Word V L) (i : T) :=
  (part g (site i)).Valid (raw (cut g (site i) w))

omit [Fintype T] [Fintype V] [Fintype C] [Fintype L] in
theorem all_sites (w : Word V L) :
    g.Valid (raw w) ↔ ∀ i, legalAt g w i := by
  rw [g.split_valid id]
  exact forall_congr' fun i => (valid g (site i) (raw (cut g (site i) w))).symm

variable {g} (D : g.Setting s) {u : T → K}

def OnSite (u : T → K) (v : Word V L → K) (i : T) :=
  ∀ y, sectionAt g (site i) y v ∈ fixedSpace (restrict (site i) D) (u ∘ Subtype.val) L

theorem on_site (hc : Function.Injective D.c) (hg : Function.Surjective g.tag)
    {v : Word V L → K} (hv : v ∈ fixedSpace D u L) (i : T) : OnSite D u v i :=
  section_mem (site i) D ⊥ hc hg (preserved _ _ _ (support_bot _ D hc))
    (bottom_point _ hc u) 0 hv

/-- Propagate the zero condition one piece at a time. We do not assume
that the equations defining different pair flags are independent. -/
theorem vanish_sites (hc : Function.Injective D.c) {v : Word V L → K}
    (hm : ∀ i, OnSite D u v i) (hv : ∀ i : Index g L, v i.val = 0)
    (S : Finset T) (w : Word V L) (h : ∀ i, i ∉ S → legalAt g w i) : v w = 0 := by
  induction S using Finset.induction_on generalizing w with
  | empty => exact hv ⟨w,(all_sites g w).mpr (fun i => h i (notMem_empty _))⟩
  | @insert i S hi ih =>
    let y := cut g (Outside (site i)) w
    have he : sectionAt g (site i) y v = 0 := by
      apply sep_unique _ (inj _ D hc) (hm i y)
      intro a
      change v (paste g (site i) a.val (cut g (Outside (site i)) w)) = 0
      apply ih
      intro j hj
      by_cases hji : j = i
      · subst j
        rw [legalAt,cut_paste]
        exact a.property
      · rw [legalAt,unaffected g hji]
        exact h j (by simp [hji,hj])
    have hf := congrFun he (cut g (site i) w)
    change v (paste g (site i) (cut g (site i) w) (cut g (Outside (site i)) w)) = 0 at hf
    rwa [paste_cut] at hf

theorem singles (hc : Function.Injective D.c) (hg : Function.Surjective g.tag)
    (v : Word V L → K) : v ∈ fixedSpace D u L ↔ ∀ i, OnSite D u v i := by
  refine ⟨on_site D hc hg,fun h => ?_⟩
  obtain ⟨z,hz,he⟩ := rows_ext D ⊥ hc (bottom_point D hc u) 0 v
  have hd (i) : OnSite D u (v-z) i := by
    intro y
    rw [map_sub]
    exact Submodule.sub_mem _ (h i y) (on_site D hc hg hz i y)
  have hz' (i : Index g L) : (v-z) i.val = 0 :=
    sub_eq_zero.mpr (he i (bot_degree D _ hc i).le)
  have hr : v - z = 0 := funext fun w =>
    vanish_sites D hc hd hz' univ w (fun i hi => (hi (mem_univ i)).elim)
  exact (sub_eq_zero.mp hr).symm ▸ hz

end Split

end Collisions

end
end CommutingLifts
