module

public import OrderedTranslation.Scalars

@[expose] public section

/-!
# The subgroup detected after the rotation sum

Projected elements need not have a homogeneous representative before
averaging.  Everything one step deeper is in this subgroup.
-/

namespace OrderedPhases.Translation

variable {X : Type*} [AddGroup X] {p : ℕ} [Fact p.Prime] {r : ℕ}
  {F K : Functions X p}

omit [Fact p.Prime] in
theorem Deep.product (h : Deep r F) (k : Deep r K) : Deep r (F*K) :=
  fun ℓ => Subgroup.mul_mem _ (h ℓ) (k ℓ)

omit [Fact p.Prime] in
theorem Deep.inverse (h : Deep r F) : Deep r F⁻¹ :=
  fun ℓ => Subgroup.inv_mem _ (h ℓ)

theorem average_map (_h : Deep r F) (k : Deep r K) (ℓ : Dual X p) :
    trunc _ (r+1) (average (F*K) ℓ) =
      trunc _ (r+1) (average F ℓ) * trunc _ (r+1) (average K ℓ) := by
  unfold average
  generalize units p = ts
  induction ts with
  | nil => simp; exact (one_mul _).symm
  | cons t ts ih =>
    simp only [List.map_cons,List.prod_cons,Pi.mul_apply]
    rw [map_mul (rotate t),Pi.mul_apply,map_mul,map_mul,ih,map_mul,map_mul]
    have hc := trunc_commute r (k.rotate t ℓ)
      (((ts.map (fun t => rotate t F)).prod) ℓ)
    simp only [mul_assoc]
    rw [← mul_assoc (trunc _ _ (rotate t K ℓ)),hc.eq,mul_assoc]

def Projected (X : Type*) [AddGroup X] (p r : ℕ) [Fact p.Prime] :
    Subgroup (Functions X p) where
  carrier := {F | Deep r F ∧ ∃ C ∈ ⁅universal X p,universal X p⁆, ∀ ℓ,
    trunc _ (r+1) (average F ℓ) = trunc _ (r+1) (C ℓ)}
  one_mem' := ⟨fun _ => Subgroup.one_mem _, 1, Subgroup.one_mem _, by simp [average]⟩
  mul_mem' := by
    rintro F K ⟨h,C,hC,hc⟩ ⟨k,D,hD,hd⟩
    refine ⟨h.product k,C*D,Subgroup.mul_mem _ hC hD,fun ℓ => ?_⟩
    rw [average_map h k,hc,hd,Pi.mul_apply,map_mul]
  inv_mem' := by
    rintro F ⟨h,C,hC,hc⟩
    refine ⟨h.inverse,C⁻¹,Subgroup.inv_mem _ hC,fun ℓ => ?_⟩
    have he := average_map h.inverse h ℓ
    rw [inv_mul_cancel,show average (1 : Functions X p) = 1 by simp [average],
      Pi.one_apply,map_one,hc] at he
    rw [Pi.inv_apply,map_inv]
    exact eq_inv_of_mul_eq_one_left he.symm

theorem projected_deeper (h : Deep (r+1) F) : F ∈ Projected X p r := by
  refine ⟨fun ℓ => lowerCentralSeries_antitone (Nat.le_succ r) (h ℓ),
    1,Subgroup.one_mem _,fun ℓ => ?_⟩
  rw [Pi.one_apply,map_one,trunc_one]
  exact average_deep h ℓ

theorem projected_congr (h : F ∈ Projected X p r)
    (he : ∀ ℓ, trunc _ (r+1) (K ℓ) = trunc _ (r+1) (F ℓ)) :
    K ∈ Projected X p r := by
  apply ((Projected X p r).mul_mem_cancel_right ((Projected X p r).inv_mem h)).mp
  apply projected_deeper
  intro ℓ
  rw [Pi.mul_apply,Pi.inv_apply,← trunc_one,map_mul,map_inv,he,mul_inv_cancel]

theorem projected_invariant (h : F ∈ Projected X p r) (hinv : Invariant r F) :
    ∃ C ∈ ⁅universal X p,universal X p⁆,
      ∀ ℓ, trunc _ (r+1) (F ℓ) = trunc _ (r+1) (C ℓ) := by
  obtain ⟨hd,C,hC,hc⟩ := h
  refine ⟨C⁻¹,Subgroup.inv_mem _ hC,fun ℓ => ?_⟩
  rw [Pi.inv_apply,map_inv,← hc]
  unfold Invariant at hinv
  have he : trunc _ (r+1) (average F ℓ) = (trunc _ (r+1) (F ℓ))^(p-1) := by
    simp only [average,Pi.list_prod_apply,map_list_prod,List.map_map,Function.comp_def,
      hinv,List.map_const',List.prod_replicate,units,Finset.length_toList,
      Finset.card_univ,ZMod.card_units]
  rw [he,← mul_eq_one_iff_eq_inv,← pow_succ',
    Nat.sub_add_cancel (Fact.out : p.Prime).pos,layer_exponent (hd ℓ)]

end OrderedPhases.Translation
