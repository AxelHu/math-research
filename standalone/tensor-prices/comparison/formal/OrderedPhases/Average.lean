module

public import OrderedPhases.Initial
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

@[expose] public section

/-!
# Rotation product

The ordered product over the nonzero scalars is a function on the
entire dual. Its layer is invariant under rotation, independently of
the enumeration. On the prescribed cone every factor is the original
word, with equality before passage to any quotient.
-/

noncomputable section

namespace OrderedPhases.Translation

variable {X J : Type*} [AddGroup X] {p : ℕ}

def Deep (r : ℕ) (F : Functions X p) : Prop := ∀ ℓ, F ℓ ∈ lowerCentralSeries _ r

def Derived (F : Functions X p) : Prop := ∀ ℓ, F ℓ ∈ ⁅N (ZMod p),N (ZMod p)⁆

def Invariant (r : ℕ) (F : Functions X p) : Prop :=
  ∀ (t : (ZMod p)ˣ) ℓ, trunc _ (r+1) (rotate t F ℓ) = trunc _ (r+1) (F ℓ)

theorem dilation_kernel (t : ZMod p) : (N (ZMod p)).map (dilation t) ≤ N (ZMod p) := by
  apply Subgroup.map_le_iff_le_comap.mpr
  apply kernel_le
  intro s
  rw [Subgroup.mem_comap,dilation_u]
  exact u_mem _

theorem Derived.rotate {F : Functions X p} (h : Derived F) (t : (ZMod p)ˣ) :
    Derived (Translation.rotate t F) := by
  have he : ⁅N (ZMod p),N (ZMod p)⁆.map (dilation (↑t⁻¹)) ≤ ⁅N (ZMod p),N (ZMod p)⁆ := by
    rw [Subgroup.map_commutator]
    exact Subgroup.commutator_mono (dilation_kernel _) (dilation_kernel _)
  exact fun ℓ => he ⟨_,h (scale t ℓ),rfl⟩

theorem Deep.rotate {r : ℕ} {F : Functions X p} (h : Deep r F) (t : (ZMod p)ˣ) :
    Deep r (Translation.rotate t F) :=
  fun ℓ => lowerCentralSeries.map (dilation (↑t⁻¹)) _ ⟨_,h (scale t ℓ),rfl⟩

variable [Fact p.Prime]

def units (p : ℕ) [Fact p.Prime] : List (ZMod p)ˣ := Finset.univ.toList

def average (F : Functions X p) : Functions X p :=
  ((units p).map fun t => rotate t F).prod

theorem average_mem {F : Functions X p} (h : F ∈ band X p) : average F ∈ band X p := by
  apply Subgroup.list_prod_mem
  intro g hg
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hg
  exact band_rotate t h

theorem average_derived {F : Functions X p} (h : Derived F) : Derived (average F) := by
  intro ℓ
  rw [average,Pi.list_prod_apply,List.map_map]
  apply Subgroup.list_prod_mem
  intro g hg
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hg
  exact h.rotate t ℓ

theorem average_deep {r : ℕ} {F : Functions X p} (h : Deep r F) : Deep r (average F) := by
  intro ℓ
  rw [average,Pi.list_prod_apply,List.map_map]
  apply Subgroup.list_prod_mem
  intro g hg
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hg
  exact h.rotate t ℓ

theorem units_perm (s : (ZMod p)ˣ) : ((units p).map (fun t => t*s)).Perm (units p) := by
  have h : (units p).Nodup := Finset.nodup_toList _
  apply (List.perm_ext_iff_of_nodup (h.map (mul_left_injective s)) h).mpr
  intro a
  simp only [units,List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and,iff_true]
  exact ⟨a*s⁻¹,inv_mul_cancel_right _ _⟩

theorem average_invariant {r : ℕ} {F : Functions X p} (h : Deep r F) :
    Invariant r (average F) := by
  intro s ℓ
  let f (t : (ZMod p)ˣ) := trunc _ (r+1) (rotate t F ℓ)
  have he := ((units_perm s).map f).symm
  have hp : ((units p).map f).Pairwise Commute := by
    rw [List.pairwise_map]
    exact List.pairwise_of_forall (fun t _ => trunc_commute r (h.rotate t ℓ) _)
  have hh := (he.prod_eq' hp).symm
  simp only [average,map_list_prod,Pi.list_prod_apply,List.map_map,Function.comp_def,rotate_comp]
  simpa only [List.map_map,Function.comp_def,f] using hh

theorem average_cone (R : J → Dual X p) {F g : Functions X p}
    (hg : g ∈ universal X p) (h : ∀ ℓ ∈ cone R, F ℓ = g ℓ)
    {ℓ : Dual X p} (hℓ : ℓ ∈ cone R) : average F ℓ = g ℓ ^ (p-1) := by
  have he (t : (ZMod p)ˣ) : rotate t F ℓ = g ℓ := by
    change dilation _ (F (scale _ _)) = _
    rw [h _ (cone_scale R hℓ _)]
    exact congrFun (fixed_word t hg) ℓ
  simp only [average,Pi.list_prod_apply,List.map_map,Function.comp_def,he,
    List.map_const',List.prod_replicate,units,Finset.length_toList,Finset.card_univ,ZMod.card_units]

end OrderedPhases.Translation
