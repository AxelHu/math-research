module

public import PriceAttain.Geometry

/-! Exact spectrum realization at all alphabet dimensions on one readout list. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Attain

open PhasePrices.Polar PhasePrices.Witt.Path Finset
open scoped Classical

variable {K : Type*} [Field K] {X : Type*} [Fintype X] {m d n r p a : ℕ}

variable {S : Finset (X → K)}

open PhasePrices.Spectrum

/-- The values and minimality conditions for the two orders. -/
def Orders {V : Type*} [AddCommGroup V] [Module K V] {I : Type*} [Fintype I]
    (L : I → V →ₗ[K] K) (f : (Fin m → V) → UnitAddCircle) (r n : ℕ) : Prop :=
  let U := fun j => axes m (L j).toAddMonoidHom
  Local (fun j => axes (r+1) (U j)) (dd (r+1) f) ∧
  (∀ s : ℕ, Local (fun j => axes (s+1) (U j)) (dd (s+1) f) → r ≤ s) ∧
  DegreeLT (n+1) f ∧
  (∀ s : ℕ, ∀ g, Local U g → DegreeLT (s+1) (f-g) → n ≤ s)

theorem orders_of_exact {T : Finset (X → K)} {f : (Fin m → X → K) → UnitAddCircle}
    (h : Exact (readings m T) f r n) :
    Orders (fun j : T => row j.val) f r n := by
  refine ⟨h.1.1,fun _ => h.joint_min,h.1.2.1,?_⟩
  intro s g hg hd
  by_contra! hlt
  apply h.1.2.2
  refine ⟨g,hg,?_⟩
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hlt))
  exact degree_mono hd (by omega)

/-- A single finite-dimensional readout system realizes all numerically
admissible pairs at fixed r, for every alphabet dimension. Coordinates
are retained so the connectedness and normalized field conditions refer
to the displayed basis. -/
theorem attainment [Fintype K] [hp : Fact p.Prime] [CharP K p] [NeZero a]
    (ha : Fintype.card K = p^a) (hr : 2 ≤ r) :
    ∃ (Y : Type) (_ : Fintype Y) (S : Finset (Y → K)),
      2 ≤ Module.finrank K (Y → K) ∧
      (∀ j : S, row j.val ≠ 0) ∧
      (∀ i j : S, ∀ z : K, row i.val = z • row j.val → i = j) ∧
      Submodule.span K (Set.range (fun i : S => row i.val)) = ⊤ ∧
      Frame S ∧ Connected S ∧ FullField S ∧
      ∀ (m n : ℕ), 0 < m → Possible p a m r n →
        ∃ f : (Fin m → Y → K) → UnitAddCircle,
          (∀ x, p • f x = 0) ∧ Orders (fun j : S => row j.val) f r n := by
  obtain ⟨Y,hY,S,hy,hs,h⟩ := universal ha hr
  refine ⟨Y,hY,S,by rwa [Module.finrank_pi],hs.nonzero,hs.distinct,hs.span,
    hs,hs.connected,hs.fullField hy,?_⟩
  intro m n hm hn
  obtain ⟨f,ht,hf⟩ := h m n hm hn
  exact ⟨f,ht,orders_of_exact hf⟩

end PhasePrices.Attain
