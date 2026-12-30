module

public import OrderedTranslation.Mask

@[expose] public section

/-!
# Isolating one ray inside the derived group

The coefficient may only be prescribed modulo the next layer.
No generating assumption on the finite evaluation set is used.
-/

namespace OrderedPhases.Translation

open scoped Classical

variable {X : Type*} [AddGroup X] {p r : ℕ} [Fact p.Prime]
  {F : Functions X p} {S : Finset X}

theorem ray_word (hd : Deep r F) (hh : Homogeneous r F)
    (hs : ∀ ℓ k : Dual X p, (∀ z ∈ S, ℓ z = k z) →
      trunc _ (r+1) (F ℓ) = trunc _ (r+1) (F k))
    (hl : (S.card - 1) * (p-1) < r+1)
    (a : Dual X p) (x : X) (hx : x ∈ S) (hnz : a x ≠ 0)
    {g : Ambient (ZMod p)} (hn : g ∈ ⁅N (ZMod p),N (ZMod p)⁆)
    (he : trunc _ (r+1) (F a) = trunc _ (r+1) g) :
    ∃ C ∈ ⁅universal X p,universal X p⁆, ∀ ℓ, trunc _ (r+1) (C ℓ) =
      if ray S ℓ = ray S a then trunc _ (r+1) (F ℓ) else 1 := by
  have hg : g ∈ lowerCentralSeries _ r := by
    have h : g * (F a)⁻¹ ∈ lowerCentralSeries _ (r+1) := by
      rw [← trunc_one,map_mul,map_inv,he,mul_inv_cancel]
    exact ((lowerCentralSeries _ r).mul_mem_cancel_right (Subgroup.inv_mem _ (hd a))).mp
      (lowerCentralSeries_antitone (Nat.le_succ r) h)
  let y := ((a x)⁻¹).val • x
  let w := fun z => z - (a z).val • y
  let ys := (S.erase x).toList.map w
  let b := r+1 - (S.card - 1) * (p-1)
  have hb : 0 < b := by unfold b; omega
  have ht : b + (p-1) * ys.length = r+1 := by
    simp only [b,ys,List.length_map,Finset.length_toList,Finset.card_erase_of_mem hx]
    rw [Nat.mul_comm (p-1)]
    omega
  have ha (ℓ : Dual X p) : ℓ y = (a x)⁻¹ * ℓ x := by
    simp [y,nsmul_eq_mul]
  have hw (ℓ : Dual X p) (z : X) : ℓ (w z) = ℓ z - ℓ y * a z := by
    simp [w,nsmul_eq_mul,mul_comm]
  obtain ⟨C,hC,hc⟩ := mask_word hg hn y (List.replicate b y) ys
    (by rw [List.length_replicate,Nat.mul_comm ys.length,ht])
  refine ⟨C,hC,fun ℓ => ?_⟩
  rw [hc,show (monomial (List.replicate b y) ℓ : ZMod p) = ℓ y ^ b by
    simp [monomial,List.map_replicate]]
  split
  · rename_i hr
    obtain ⟨t,hts⟩ := ray_ratio hr
    have hy : ℓ y = t := by
      rw [ha,hts x hx,mul_comm t,← mul_assoc,inv_mul_cancel₀ hnz,one_mul]
    have heq : ∀ z ∈ S, ℓ z = scale (ℓ y) a z := by
      intro z hz
      change ℓ z = ℓ y * a z
      rw [hy,hts z hz]
    rw [hs ℓ _ heq,hh,map_pow _ (F a),he,← map_pow (trunc _ (r+1)) g]
    apply exponent_congr hg
    rw [ZMod.natCast_zmod_val,Nat.cast_pow,ZMod.natCast_zmod_val]
    by_cases h : ℓ y = 0
    · simp [h,zero_pow hb.ne']
    have hm : mask y ys ℓ = 1 := by
      apply mask_one h
      intro u hu
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
      have hzS := (Finset.mem_erase.mp (Finset.mem_toList.mp hz)).2
      rw [hw,hy,hts z hzS,sub_self]
    rw [hm,mul_one,← ht,pow_add,pow_mul,ZMod.pow_card_sub_one_eq_one h,one_pow,mul_one]
  rename_i hr
  by_cases h : ℓ y = 0
  · simp [h,zero_pow hb.ne']
    exact (trunc (Ambient (ZMod p)) (r+1)).map_one
  have hm : mask y ys ℓ = 0 := by
    apply mask_zero h
    by_contra! hz
    apply hr
    apply ray_eq h
    intro z hzS
    by_cases hzx : z = x
    · rw [hzx,ha,mul_comm _ (a x),← mul_assoc,mul_inv_cancel₀ hnz,one_mul]
    have hew := hz (w z) (List.mem_map.mpr
      ⟨z,Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hzx,hzS⟩),rfl⟩)
    rwa [hw,sub_eq_zero] at hew
  simp [hm]
  exact (trunc (Ambient (ZMod p)) (r+1)).map_one

end OrderedPhases.Translation
