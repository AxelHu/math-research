module
public import CommutingLifts.CumulantsMinima

/-!
# Forest coordinate change for the original spline congruences
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Paths

open MvPolynomial Equiv

/-- Roots point to themselves. Orient every path toward its initial root.
The construction works for any forest with a decreasing rank. -/
structure Forest (V : Type*) where
  par : V → V
  rank : V → ℕ
  drop : ∀ v, par v ≠ v → rank (par v) < rank v

namespace Forest

variable {V K A : Type*} [DecidableEq V] [CommRing K] [CommRing A] [Algebra K A]
    (F : Forest V)

/-- Use the variable attached to each nonroot for the difference between
it and its parent. The cumulative sum recovers the vertex variable. -/
def value (v : V) : MvPolynomial V K :=
  if h : F.par v = v then X v else X v + value (F.par v)
termination_by F.rank v
decreasing_by exact F.drop v h

def change : MvPolynomial V K →ₐ[K] MvPolynomial V K :=
  aeval F.value

theorem edge (v : V) (hv : F.par v ≠ v) :
    F.change (X v - X (F.par v)) = (X v : MvPolynomial V K) := by
  rw [map_sub, change, aeval_X, aeval_X, value, dite_eq_right hv, add_sub_cancel_right]

def differences (z : V → A) (v : V) : A :=
  if F.par v = v then z v else z v - z (F.par v)

theorem recover (z : V → A) (v : V) :
    aeval (F.differences z) (F.value v : MvPolynomial V K) = z v := by
  rw [value]
  split
  · rename_i h
    rw [aeval_X, differences, ite_eq_left h]
  · rename_i h
    rw [map_add, aeval_X, differences, ite_eq_right h, recover z (F.par v),
      sub_add_cancel]
termination_by F.rank v
decreasing_by exact F.drop v (by assumption)

theorem composition (z : V → A) :
    (aeval (F.differences z)).comp (F.change (K := K)) = aeval z := by
  apply MvPolynomial.algHom_ext
  intro v
  rw [AlgHom.comp_apply, change, aeval_X, aeval_X]
  exact F.recover z v

theorem changed_spline (f : Perm V → MvPolynomial V K)
    (v : V) (hv : F.par v ≠ v)
    (h : ∀ w, X v - X (F.par v) ∣ f w - f (w * swap (F.par v) v)) (w : Perm V) :
    X v ∣ F.change (f w) - F.change (f (w * swap (F.par v) v)) := by
  rw [← map_sub, ← F.edge v hv]
  exact map_dvd _ (h w)

theorem alt_change [Fintype V] (G : Finset (Perm V))
    (f : Perm V → MvPolynomial V K) (w : Perm V) :
    alt G (fun v => F.change (f v)) w = F.change (alt G f w) := by
  simp only [alt, map_sum, map_mul, change, aeval_C, algebraMap_eq]


variable [Fintype V] {I : Type*} [Fintype I]

/-- Here f is given on the original vertices, not in an abstract
independent-coordinate system. Consecutive edges are grouped by triples
(a,b,c) with parent of c equal to b, parent of b equal to a. -/
theorem alternating (slot : I × Bool → V) (hi : Function.Injective slot)
    (hp : ∀ i, F.par (slot (i,true)) = slot (i,false))
    (hr : ∀ e, F.par (slot e) ≠ slot e)
    (G : Finset (Perm V))
    (hg : ∀ i τ, τ ∈ G →
      τ * swap (slot (i,true)) (F.par (slot (i,false))) ∈ G)
    (f : Perm V → MvPolynomial V K)
    (hs : ∀ e w, X (slot e) - X (F.par (slot e)) ∣
      f w - f (w * swap (F.par (slot e)) (slot e)))
    (z : V → A) (x : A) (hx : ∀ e, x ∣ z (slot e) - z (F.par (slot e)))
    (w : Perm V) : x ^ Fintype.card I ∣ aeval z (alt G f w) := by
  have hac (i : I) : F.par (slot (i,false)) ≠ slot (i,true) := by
    have h₀ := F.drop _ (hr (i,false))
    have h₁ := F.drop _ (hr (i,true))
    rw [hp] at h₁
    intro he
    rw [he] at h₀
    exact (lt_asymm h₀ h₁)
  have h₁ (i : I) (v : Perm V) :
      X (slot (i,true)) ∣ F.change (f v) -
        F.change (f (v * swap (slot (i,false)) (slot (i,true)))) := by
    have h := F.changed_spline f _ (hr (i,true)) (hs (i,true)) v
    rwa [hp] at h
  let φ : MvPolynomial V K →+* A := (aeval (F.differences z)).toRingHom
  have hd (e) : x ∣ φ (X (slot e)) := by
    change x ∣ aeval (F.differences z) (X (R := K) (slot e))
    rw [aeval_X, differences, ite_eq_right (hr e)]
    exact hx e
  have h := path_divisibility slot hi
    (fun i => F.par (slot (i,false))) (fun i => slot (i,false)) (fun i => slot (i,true))
    (fun i => hr (i,false)) hac G hg (fun v => F.change (f v))
    (fun i => F.changed_spline f _ (hr (i,false)) (hs (i,false))) h₁ φ x hd w
  rw [F.alt_change] at h
  rw [← F.composition z]
  exact h


end Forest
end Paths

end Cumulants

end
end CommutingLifts
