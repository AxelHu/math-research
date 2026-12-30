module

public import PriceParity.Local
public import Mathlib.Algebra.Field.Subfield.Basic

/-! Affine rigidity of the readout support. Coordinates are among the
readouts. The edges of coefficient one connect them and touch every
readout, as after normalizing along a spanning tree. Arbitrary functions
on the individual letters are allowed. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Rectangle

open PhasePrices.Parity Module

universe u

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
  {U X Y Z : Type u} [AddCommGroup U] [Module K U]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z] {L : J → I → K}

/-- A normalized list with at least two basis coordinates. -/
structure Normalized (L : J → I → K) : Prop where
  coordinates : ∀ i, ∃ j, L j i = 1 ∧ ∀ k, k ≠ i → L j k = 0
  touch : ∀ j, ∃ i, L j i = 1
  connected : ∀ i k, Relation.ReflTransGen
    (fun a b => ∃ j, L j a = 1 ∧ L j b = 1) i k
  distinct : ∃ i k : I, i ≠ k
  generates : Subfield.closure (Set.range fun ji : J × I => L ji.1 ji.2) = ⊤

omit [Fintype I] [Fintype J] [Nonempty J] in
theorem Normalized.branch (h : Normalized L) :
    ∃ j i k, L j i = 1 ∧ L j k = 1 ∧ i ≠ k := by
  by_contra! hn
  obtain ⟨i,k,hi⟩ := h.distinct
  apply hi
  clear hi
  induction h.connected i k with
  | refl => rfl
  | tail _ he ih =>
    obtain ⟨j,ha,hb⟩ := he
    exact ih.trans (hn j _ _ ha hb)

omit [Fintype I] [Fintype J] [Nonempty J] in
theorem Normalized.linear (h : Normalized L) (a : X →+ Y)
    (he : ∀ j i x, a (L j i • x) = L j i • a x) (c : K) :
    ∀ x, a (c • x) = c • a x := by
  have hc : c ∈ Subfield.closure (Set.range fun ji : J × I => L ji.1 ji.2) := by
    rw [h.generates]
    trivial
  refine Subfield.closure_induction (motive := fun r _ => ∀ x, a (r • x) = r • a x)
    ?_ ?_ ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨⟨j,i⟩,rfl⟩
    exact he j i
  · simp
  · intro r s _ _ hr hs x
    rw [add_smul,add_smul,map_add,hr,hs]
  · intro r _ hr x
    rw [neg_smul,neg_smul,map_neg,hr]
  · intro r _ hr x
    by_cases h0 : r = 0
    · simp [h0]
    have e := hr (r⁻¹ • x)
    rw [smul_inv_smul₀ h0] at e
    rw [e,inv_smul_smul₀ h0]
  · intro r s _ _ hr hs x
    rw [mul_smul,mul_smul,hr,hs]

omit [Fintype J] [Nonempty J] in
theorem read_axis [DecidableEq I] (L : J → I → K) (j : J) (i : I) (x : X) :
    read L j (Pi.single i x) = L j i • x := by
  change ∑ k, L j k • (Pi.single i x : I → X) k = _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),Pi.single_eq_same]
  intro k _ h
  rw [Pi.single_eq_of_ne h,smul_zero]

omit [Fintype J] [Nonempty J] in
theorem read_coordinate {j : J} {i : I} (hi : L j i = 1)
    (hk : ∀ k, k ≠ i → L j k = 0) (x : I → X) : read L j x = x i := by
  change ∑ k, L j k • x k = _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),hi,one_smul]
  intro k _ h
  rw [hk k h,zero_smul]

omit [Fintype J] [Nonempty J] in
/-- Recover the same linear map simultaneously at every coordinate.
The domain map need not even be bijective in this step. -/
theorem Normalized.centered (h : Normalized L) {v : (I → X) → I → Y} (hv : v 0 = 0)
    (e : ∀ j, ∃ a : X → Y, ∀ w, read L j (v w) = a (read L j w)) :
    ∃ P : X →ₗ[K] Y, ∀ w, v w = P ∘ w := by
  classical
  choose a ha using e
  choose r hr hs using h.coordinates
  have coord (w : I → X) (i : I) : v w i = a (r i) (w i) := by
    simpa only [read_coordinate (hr i) (hs i)] using ha (r i) w
  have hz (i : I) : a (r i) 0 = 0 := by
    simpa only [hv,Pi.zero_apply] using (coord 0 i).symm
  have ax (i : I) (x : X) : v (Pi.single i x) = Pi.single i (a (r i) x) := by
    funext k
    rw [coord]
    by_cases he : k = i
    · subst k
      rw [Pi.single_eq_same,Pi.single_eq_same]
    rw [Pi.single_eq_of_ne he,Pi.single_eq_of_ne he,hz]
  have edge (j : J) (i : I) (x : X) : L j i • a (r i) x = a j (L j i • x) := by
    have he := ha j (Pi.single i x)
    rwa [ax,read_axis,read_axis] at he
  have unit (j : J) (i : I) (he : L j i = 1) : a (r i) = a j := by
    funext x
    simpa only [he,one_smul] using edge j i x
  obtain ⟨j,i,k,hi,hk,hik⟩ := h.branch
  have common (l : I) : a (r l) = a (r i) := by
    induction h.connected i l with
    | refl => rfl
    | tail _ he ih =>
      obtain ⟨t,ha',hb'⟩ := he
      exact (unit t _ hb').trans ((unit t _ ha').symm.trans ih)
  have rows (t : J) : a t = a (r i) := by
    obtain ⟨l,hl⟩ := h.touch t
    exact (unit t l hl).symm.trans (common l)
  have hadd (x y : X) : a (r i) (x+y) = a (r i) x + a (r i) y := by
    have hs' : v (Pi.single i x + Pi.single k y) =
        Pi.single i (a (r i) x) + Pi.single k (a (r i) y) := by
      funext l
      rw [coord,common,Pi.add_apply,Pi.add_apply]
      by_cases hl : l = i
      · subst l
        simp [Pi.single_eq_of_ne hik]
      by_cases hl' : l = k
      · subst l
        simp [Pi.single_eq_of_ne hl]
      simp [Pi.single_eq_of_ne hl,Pi.single_eq_of_ne hl',hz]
    have he := ha j (Pi.single i x + Pi.single k y)
    simpa only [hs',map_add,read_axis,hi,hk,one_smul,rows j] using he.symm
  let d : X →+ Y := AddMonoidHom.mk' (a (r i)) hadd
  have hscl (t : J) (l : I) (x : X) : d (L t l • x) = L t l • d x := by
    change a (r i) (L t l • x) = L t l • a (r i) x
    simpa only [common l,rows t] using (edge t l x).symm
  exact ⟨⟨d,h.linear d hscl⟩,fun w => funext fun l => by rw [coord,common]; rfl⟩

omit [Fintype J] [Nonempty J] in
theorem Normalized.affine (h : Normalized L) (u : (I → X) ≃ (I → Y))
    (e : ∀ j, ∃ a : X → Y, ∀ w, read L j (u w) = a (read L j w)) :
    ∃ P : X ≃ₗ[K] Y, ∀ w, u w = (P ∘ w) + u 0 := by
  let v := fun w => u w - u 0
  have hv (j : J) : ∃ a : X → Y, ∀ w, read L j (v w) = a (read L j w) := by
    obtain ⟨d,hd⟩ := e j
    exact ⟨fun x => d x - d 0,fun w => by unfold v; rw [map_sub,hd,hd,map_zero]⟩
  obtain ⟨P,hP⟩ := h.centered (v := v) (sub_self _) hv
  obtain ⟨i,_,_⟩ := h.distinct
  have hinj : Function.Injective P := by
    intro x y he
    have hw : v (fun _ => x) = v (fun _ => y) := by
      rw [hP,hP]
      exact funext fun _ => he
    exact congrFun (u.injective (sub_left_inj.mp hw)) i
  have hsur : Function.Surjective P := by
    intro y
    obtain ⟨w,hw⟩ := u.surjective ((fun _ => y) + u 0)
    refine ⟨w i,?_⟩
    have he := hP w
    unfold v at he
    rw [hw,add_sub_cancel_right] at he
    exact (congrFun he i).symm
  exact ⟨LinearEquiv.ofBijective P ⟨hinj,hsur⟩,fun w => sub_eq_iff_eq_add.mp (hP w)⟩

end PhasePrices.Rectangle
