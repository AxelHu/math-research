module
public import CommutingLifts.CumulantsCubeCone

/-!
# Equivariant kernel iteration and the terminal cube
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Cube
open Vertex
open scoped Classical

variable {K : Type*} [CommRing K] {n : ℕ}

namespace Box
variable {X Y : Box K n} {B D : Box K (n+1)}

namespace Kernels
variable (r : Kernels X B) {p : ℕ} {M : Type*} [AddCommGroup M] [Module K M]

def extend (S : X.Representatives p M) : B.Representatives p M where
  rep := r.embed.comp S.rep
  degree m := by rw [LinearMap.comp_apply,r.degree,S.degree]
  closed m := by rw [LinearMap.comp_apply,r.respects,S.closed,map_zero]
  detect m u hu := by
    obtain ⟨v,hv⟩ := r.reflect (S.rep m) u hu
    exact S.detect m v hv
  cover x hx dx := by
    obtain ⟨y,u,dy,hy⟩ := r.reduce x dx
    have hz : X.diff (X.proj p y) = 0 := by rw [← shifts,dy,map_zero]
    obtain ⟨m,v,hv⟩ := S.cover _ (project_twice p y) hz
    refine ⟨m,r.embed v + B.proj ((p : ℤ)-1) u,?_⟩
    calc
      x = B.proj p (r.embed y + B.diff u) := by rw [← hy,hx]
      _ = _ := by
        rw [map_add,r.degree,hv,map_add,map_add,r.respects,← shifts,sub_add_cancel,
          LinearMap.comp_apply,add_assoc]

theorem equivariance (S : X.Representatives p M)
    (a : X.Family X) (b : B.Family B) (u : Module.End K M)
    (he : ∀ i v, b (bit false i) (r.j i v) = r.j i (a i v))
    (hs : ∀ m, pointwise a (S.rep m) = S.rep (u m)) (m : M) :
    pointwise b ((r.extend S).rep m) = (r.extend S).rep (u m) := by
  change pointwise b (r.embed (S.rep m)) = r.embed (S.rep (u m))
  rw [← hs]
  apply B.parts
  · rw [face,r.core,r.core]
    exact funext fun i => he i _
  · rw [face,r.rest,r.rest,map_zero]

end Kernels

/-- If all arrows vanish, representatives are simply the whole layer,
in any system of vertex coordinates. -/
def leaf (X : Box K n) (p : ℕ) (h : X.Vanishes)
    {M : Type*} [AddCommGroup M] [Module K M] (e : ∀ i : Layer n p, M ≃ₗ[K] X.V i.val) :
    X.Representatives p (Layer n p → M) where
  rep := LinearMap.pi fun i => if hi : weight i = p then
    (e ⟨i,hi⟩).toLinearMap.comp (LinearMap.proj ⟨i,hi⟩) else 0
  degree m := by
    apply (fixed_iff _ _).mpr
    intro i hi
    have hn : weight i ≠ p := by omega
    rw [LinearMap.pi_apply,dite_eq_right hn,LinearMap.zero_apply]
  closed _ := diff_zero h _
  detect m u hu := by
    rw [diff_zero h] at hu
    funext i
    apply (e i).injective
    have he := congrFun hu.symm i.val
    rw [LinearMap.pi_apply,dite_eq_left i.property] at he
    rw [Pi.zero_apply,map_zero]
    exact he
  cover x hx _ := by
    refine ⟨fun i => (e i).symm (x i.val),0,?_⟩
    rw [map_zero,add_zero]
    funext i
    rw [LinearMap.pi_apply]
    split
    · rename_i hi
      exact ((e ⟨i,hi⟩).apply_symm_apply _).symm
    · exact (fixed_iff _ _).mp hx i (by omega)

theorem leaf_act (X : Box K n) (p : ℕ) (h : X.Vanishes)
    {M : Type*} [AddCommGroup M] [Module K M] (e : ∀ i : Layer n p, M ≃ₗ[K] X.V i.val)
    (a : X.Family X) (u : Module.End K M)
    (he : ∀ i m, a i.val (e i m) = e i (u m)) (m : Layer n p → M) :
    pointwise a ((X.leaf p h e).rep m) = (X.leaf p h e).rep (fun i => u (m i)) := by
  funext i
  change a i ((X.leaf p h e).rep m i) = _
  simp only [leaf,LinearMap.pi_apply]
  split
  · rename_i hi
    exact he ⟨i,hi⟩ (m ⟨i,hi⟩)
  · rw [LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

end Box
end Cube

end Cumulants

end
end CommutingLifts
