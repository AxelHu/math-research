module

public import PriceSpike.Socle

/-! A single construction for one or several alphabet coordinates.
At one coordinate it uses an omitted projective direction. With two or
more coordinates distinct centers force the obstruction for every list. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Spike

open PhasePrices.Polar PhasePrices.Witt Finset

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {p a s m : ℕ}

def basisAxis (b : Module.Basis (Fin s) K V) (i : Fin m × Fin s) :
    K →+ (Fin m → V) :=
  (slot V i.1).comp (AddMonoidHom.mk' (fun t : K => t • b i.2)
    (fun x y => add_smul x y _))

theorem basisAxis_total (b : Module.Basis (Fin s) K V) (w : Fin m × Fin s → K)
    (j : Fin m) :
    (∑ i, basisAxis b i (w i)) j = b.equivFun.symm (fun i => w (j,i)) := by
  rw [Fintype.sum_prod_type,Finset.sum_apply,Module.Basis.equivFun_symm_apply]
  simp only [Finset.sum_apply]
  change (∑ c, ∑ i, (Pi.single c (w (c,i) • b i) : Fin m → V) j) = _
  rw [sum_eq_single j]
  · simp
  · intro c _ hc
    simp [hc.symm]
  · simp

theorem basisAxis_bijective (b : Module.Basis (Fin s) K V) (m : ℕ) :
    Function.Bijective (fun w : Fin m × Fin s → K => ∑ i, basisAxis b i (w i)) := by
  constructor
  · intro v w h
    funext ⟨j,i⟩
    have he := congrFun h j
    dsimp only at he
    rw [basisAxis_total,basisAxis_total] at he
    exact congrFun (b.equivFun.symm.injective he) i
  intro x
  refine ⟨fun i => b.equivFun (x i.1) i.2,?_⟩
  funext j
  dsimp only
  rw [basisAxis_total]
  exact b.equivFun.symm_apply_apply (x j)

theorem basisAxis_read (L : V →ₗ[K] K) (b : Module.Basis (Fin s) K V)
    (i : Fin m × Fin s) :
    (axes m L.toAddMonoidHom).comp (basisAxis b i) =
      (slot K i.1).comp (scale (L (b i.2))) := by
  rw [basisAxis,← AddMonoidHom.comp_assoc,axes_slot,AddMonoidHom.comp_assoc]
  congr 1
  apply AddMonoidHom.ext
  intro t
  change L (t • b i.2) = L (b i.2) * t
  rw [map_smul,smul_eq_mul,mul_comm]

variable [Fintype K] [Fintype V] [Fintype ι] [Nonempty ι]
variable [hp : Fact p.Prime] [CharP K p]

/-- The full joint difference of a spike of additive order p is nonlocal.
It suffices that no readout is supported precisely at the selected center
on every alphabet coordinate at once. -/
theorem spike_one (ha : Fintype.card K = p^a) (L : ι → V →ₗ[K] K)
    (b : Module.Basis (Fin s) K V) (r : Fin m → Fin s)
    (hh : ∀ j, ¬ ∀ c i, L j (b i) ≠ 0 ↔ i = r c)
    (z : Fin m → V) (t : UnitAddCircle) (ht : addOrderOf t = p) :
    ¬ Local (fun j => axes (a*s*m*(p-1)) (axes m (L j).toAddMonoidHom))
      (dd (a*s*m*(p-1)) (spike z t)) := by
  let c := fun i : Fin m × Fin s => (i.1,r i.1)
  refine centered_obstruction ha (basisAxis b) (basisAxis_bijective b m) c (fun _ => rfl)
    (fun j => axes m (L j).toAddMonoidHom) (fun i => slot K i.1)
    (fun j i => L j (b i.2)) (fun _ => rfl) (fun j i => basisAxis_read _ _ _) ?_ ?_ z t ht
  · intro j h
    apply hh j
    intro x i
    simpa [c,eq_comm] using h (x,i)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  ring

/-- In alphabet dimension at least two the same conclusion holds for
every nonempty finite family, including the list of all directions. -/
theorem spike_many (ha : Fintype.card K = p^a) (L : ι → V →ₗ[K] K)
    (b : Module.Basis (Fin s) K V) (hs : 2 ≤ s) (hm : 2 ≤ m)
    (z : Fin m → V) (t : UnitAddCircle) (ht : addOrderOf t = p) :
    ¬ Local (fun j => axes (a*s*m*(p-1)) (axes m (L j).toAddMonoidHom))
      (dd (a*s*m*(p-1)) (spike z t)) := by
  let r : Fin m → Fin s := fun c => if c.val = 0 then ⟨0,by omega⟩ else ⟨1,hs⟩
  apply spike_one ha L b r _ z t ht
  intro j h
  let c : Fin m := ⟨0,by omega⟩
  let d : Fin m := ⟨1,hm⟩
  have he := (h d (r c)).mp ((h c (r c)).mpr rfl)
  exact (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val he)

end PhasePrices.Spike
