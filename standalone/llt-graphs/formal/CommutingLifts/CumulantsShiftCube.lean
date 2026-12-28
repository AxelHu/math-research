module
public import CommutingLifts.CumulantsPlanLoops

/-!
# Binomial cohomology with the full symmetric-group action and grading
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Grid
open ColorTable Restrictions Setting Cube Cube.Vertex
open scoped Classical

variable {V C T L K : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] [LinearOrder L] [Fintype L]
    {g : Grid V C T} {s n : ℕ}

namespace Plan
open Equiv Stock

variable (P : g.Plan s n) (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    (d : ℕ)

variable (p : ℕ) {t m : ℕ} {Z : g.Plan t m}

/-- For each residual subset, keep one copy of the fully increased
contracted module. The rightmost degree is d and the source has the
m-p missing changes restored. -/
theorem lifts (h : P.Contracts Z) :
    ∃ r : (P.cube K (m-p+d)).Representatives p (Layer m p → Z.lastSpace K d),
      ∀ (σ : Perm V) x, Box.pointwise (P.action K (m-p+d) σ) (r.rep x) =
        r.rep (fun i => (Z.atV (final m)).rep d K σ (x i)) := by
  induction h with
  | @stop s n P h =>
    let f := P.terminalEquiv K d p h
    refine ⟨Box.leaf _ _ (P.no_edges K (n-p+d) h) f,?_⟩
    intro σ
    exact Box.leaf_act _ _ _ f _ _ (P.terminal_act K d p h σ)
  | @step s n t m Q Z H _ ih =>
    obtain ⟨r,hr⟩ := ih
    let L := Q.kernels K (m-p+d) H
    refine ⟨L.extend r,?_⟩
    intro σ
    let a : Module.End K (Layer m p → Z.lastSpace K d) :=
      LinearMap.pi fun i => ((Z.atV (final m)).rep d K σ).comp (LinearMap.proj i)
    exact L.equivariance r _ _ a (Q.kernel_act K (m-p+d) H σ) (hr σ)

theorem small_cycles (h : P.Contracts Z) (hd : p > m ∨ d + p < m) :
    ∀ x : (P.cube K d).All, (P.cube K d).proj p x = x → (P.cube K d).diff x = 0 →
      ∃ y, (P.cube K d).diff y = x := by
  induction h with
  | @stop s n P h =>
    intro x hx _
    refine ⟨0,?_⟩
    rw [map_zero]
    funext i
    by_cases hi : (weight i : ℤ) = p
    · have := bound i
      have hz := (P.delay h i).left_small _ K (d := d) (by omega)
      exact hz.elim _ _
    · exact ((Box.fixed_iff _ _).mp hx i hi).symm
  | @step s n t m Q Z H _ ih =>
    intro x hx dx
    let L := Q.kernels K d H
    obtain ⟨y,u,dy,hu⟩ := L.reduce x dx
    obtain ⟨v,hv⟩ := ih hd _ (Box.project_twice p y)
      (by rw [← Box.shifts,dy,map_zero])
    refine ⟨L.embed v + (Q.cube K d).proj ((p : ℤ)-1) u,?_⟩
    rw [map_add,L.respects,hv,← L.degree,← Box.shifts,sub_add_cancel,← map_add,← hu,hx]

theorem outside (h : P.Contracts Z) (hd : p > m ∨ d + p < m) :
    Subsingleton ((P.cube K d).H p) := by
  have zero (v : (P.cube K d).H p) : v = 0 := by
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact (Submodule.Quotient.mk_eq_zero _).mpr (P.small_cycles K d p h hd x.val
      x.property.1 x.property.2)
  exact ⟨fun a b => (zero a).trans (zero b).symm⟩

/-- The full signed shift cube. The number of copies is the binomial
coefficient; the action on cohomology is induced from the actual vertex actions. -/
theorem shift_cube (h : P.Contracts Z) :
    Nat.card (Layer m p) = m.choose p ∧
    (∀ x, (P.cube K d).diff ((P.cube K d).diff x) = 0) ∧
    ((p > m ∨ d + p < m) → Subsingleton ((P.cube K d).H p)) ∧
    ∃ e : (Layer m p → Z.lastSpace K d) ≃ₗ[K] (P.cube K (m-p+d)).H p,
      ∀ (σ : Perm V) x, Box.act p (P.equivariance K (m-p+d) σ) (e x) =
        e (fun i => (Z.atV (final m)).rep d K σ (x i)) := by
  obtain ⟨r,hr⟩ := P.lifts K d p h
  refine ⟨Cube.count m p, Box.square_zero (P.squares K d), P.outside K d p h, r.equiv,?_⟩
  intro σ
  let a : Module.End K (Layer m p → Z.lastSpace K d) :=
    LinearMap.pi fun i => ((Z.atV (final m)).rep d K σ).comp (LinearMap.proj i)
  exact r.equivariant _ a (hr σ)

end Plan
end Grid

end Cumulants

end
end CommutingLifts
