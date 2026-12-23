import CutOverlaps.PlaceSelectBalancePool

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
open DistinctPressure.Pressure

namespace Balance
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {F : OpenFamily Ω q.map} {s : ℝ}
    {u v w : List A} {m n j : ℕ} {W : Finset (List A)}

theorem piece (F : OpenFamily Ω q.map) (t : List A → List A)
    (live : W.Nonempty) (same : ∀ x ∈ W, (t x).Perm w) :
    ∃ U, Pool F U w ∧ U.card = (W.image (read F ∘ t)).card := by
  obtain ⟨U,types,inj,eq⟩ := representatives F (U := W.image (read F ∘ t))
    (fun y => y.Perm w) (by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      exact ⟨t x,same x hx,rfl⟩)
  have nz := live.image (read F ∘ t)
  rw [←eq,Finset.image_nonempty] at nz
  exact ⟨U,⟨nz,inj,types⟩,by rw [←eq,Finset.card_image_of_injOn inj]⟩

theorem tail_perm (h : v.Perm w) (e : (v.take j).Perm (w.take j)) :
    (v.drop j).Perm (w.drop j) := by
  apply List.perm_iff_count.mpr
  intro a
  apply Nat.add_left_cancel (n:= (v.take j).count a)
  conv_rhs => rw [List.perm_iff_count.mp e a]
  rw [←List.count_append,←List.count_append,List.take_append_drop,List.take_append_drop]
  exact List.perm_iff_count.mp h a

theorem Pool.split (h : Pool F W w) (j : ℕ) (same : ∀ x ∈ W, (x.take j).Perm (w.take j)) :
    ∃ U V, Pool F U (w.take j) ∧ Pool F V (w.drop j) ∧ W.card ≤ U.card * V.card := by
  obtain ⟨U,u,cu⟩ := piece F (List.take j) h.live same
  obtain ⟨V,v,cv⟩ := piece F (List.drop j) h.live
    (fun x hx => tail_perm (h.same x hx) (same x hx))
  refine ⟨U,V,u,v,?_⟩
  rw [cu,cv,←Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun x => (read F (x.take j),read F (x.drop j)))
  · exact fun _ hx => Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hx,Finset.mem_image_of_mem _ hx⟩
  intro x hx y hy e
  apply h.inj hx hy
  have pair := Prod.mk.inj e
  rw [←List.take_append_drop j x,←List.take_append_drop j y,read_append,
    read_append,pair.1,pair.2]

end Balance

end CutOverlaps.History.Sets.Guard
