module

public import OrderedTranslation.Layer

@[expose] public section

/-!
# A homogeneous polynomial isolating one projective direction

For finite evaluation set S and dual element a, choose x in S with
a(x) nonzero and write y = a(x)⁻¹ x using a natural representative.
The product over z in S minus x of the factors
  l(y)^(p-1) - l(z - a(z)y)^(p-1)
is 1 on the nonzero ray through a when l(y) is nonzero, and 0 on
every other ray with l(y) nonzero. A positive remaining power of
l(y) covers the hyperplane l(y) = 0. Each homogeneous product is
realized by derived words via distributivity.
-/

namespace OrderedPhases.Translation

variable {X : Type*} [AddGroup X] {p r : ℕ}

def mask (x : X) (ys : List X) (ℓ : Dual X p) : ZMod p :=
  (ys.map fun y => ℓ x ^ (p-1) - ℓ y ^ (p-1)).prod

theorem mask_word [Fact p.Prime] {g : Ambient (ZMod p)}
    (hg : g ∈ lowerCentralSeries _ r) (hn : g ∈ ⁅N (ZMod p),N (ZMod p)⁆)
    (x : X) (xs ys : List X) (hlen : xs.length + ys.length * (p-1) = r+1) :
    ∃ C ∈ ⁅universal X p,universal X p⁆, ∀ ℓ,
      trunc _ (r+1) (C ℓ) =
      trunc _ (r+1) (g ^ ((monomial xs ℓ : ZMod p) * mask x ys ℓ).val) := by
  induction ys generalizing xs with
  | nil =>
    have hl : xs.length = r+1 := by simpa using hlen
    obtain ⟨C,hC,hc⟩ := realize hg hn hl
    refine ⟨C,hC,fun ℓ => ?_⟩
    rw [hc]
    apply exponent_congr hg
    simp [mask]
  | cons y ys ih =>
    let extend (z : X) := List.replicate (p-1) z ++ xs
    have hl (z : X) : (extend z).length + ys.length * (p-1) = r+1 := by
      simp only [List.length_cons,add_mul,one_mul] at hlen
      simp only [extend,List.length_append,List.length_replicate]
      omega
    obtain ⟨A,hA,ha⟩ := ih (extend x) (hl x)
    obtain ⟨B,hB,hb⟩ := ih (extend y) (hl y)
    refine ⟨A*B⁻¹,Subgroup.mul_mem _ hA (Subgroup.inv_mem _ hB),fun ℓ => ?_⟩
    rw [Pi.mul_apply,Pi.inv_apply,map_mul,map_inv,mul_inv_eq_iff_eq_mul,ha,hb,
      ← map_mul,← pow_add]
    apply exponent_congr hg
    simp only [Nat.cast_add,ZMod.natCast_zmod_val,mask,monomial,extend,List.map_append,
      List.map_replicate,List.prod_append,List.prod_replicate,Nat.cast_mul,Nat.cast_pow,
      List.map_cons,List.prod_cons]
    ring

theorem mask_one [Fact p.Prime] {x : X} {ys : List X} {ℓ : Dual X p}
    (hx : ℓ x ≠ 0) (hy : ∀ y ∈ ys, ℓ y = 0) : mask x ys ℓ = 1 := by
  induction ys with
  | nil => simp [mask]
  | cons y ys ih =>
    have he := hy y List.mem_cons_self
    change (ℓ x ^ (p-1) - ℓ y ^ (p-1)) * mask x ys ℓ = 1
    rw [ZMod.pow_card_sub_one_eq_one hx,he,ZMod.pow_card_sub_one,
      ite_eq_right (not_not.mpr rfl),sub_zero,one_mul]
    exact ih (fun z hz => hy z (List.mem_cons_of_mem _ hz))

theorem mask_zero [Fact p.Prime] {x : X} {ys : List X} {ℓ : Dual X p}
    (hx : ℓ x ≠ 0) (hy : ∃ y ∈ ys, ℓ y ≠ 0) : mask x ys ℓ = 0 := by
  induction ys with
  | nil => simp at hy
  | cons y ys ih =>
    change (ℓ x ^ (p-1) - ℓ y ^ (p-1)) * mask x ys ℓ = 0
    by_cases h : ℓ y = 0
    · obtain ⟨z,hz,hn⟩ := hy
      rw [ih ⟨z,(List.mem_cons.mp hz).resolve_left (fun he => hn (he.symm ▸ h)),hn⟩,mul_zero]
    rw [ZMod.pow_card_sub_one_eq_one hx,ZMod.pow_card_sub_one_eq_one h,sub_self,zero_mul]

def ray (S : Finset X) (ℓ : Dual X p) : Set (S → ZMod p) :=
  {f | ∃ t : ZMod p, ∀ z : S, f z = t * ℓ z.val}

theorem ray_eq [Fact p.Prime] {S : Finset X} {ℓ a : Dual X p} {t : ZMod p}
    (ht : t ≠ 0) (h : ∀ z ∈ S, ℓ z = t * a z) : ray S ℓ = ray S a := by
  apply Set.Subset.antisymm
  · rintro f ⟨u,hu⟩
    exact ⟨u*t,fun z => by rw [hu,h z.val z.property,mul_assoc]⟩
  rintro f ⟨u,hu⟩
  refine ⟨u / t,fun z => ?_⟩
  rw [hu,h z.val z.property,← mul_assoc,div_mul_cancel₀ _ ht]

theorem ray_ratio {S : Finset X} {ℓ a : Dual X p} (h : ray S ℓ = ray S a) :
    ∃ t : ZMod p, ∀ z ∈ S, ℓ z = t * a z := by
  have hm : (fun z : S => ℓ z.val) ∈ ray S a := by
    rw [← h]
    exact ⟨1,fun _ => (one_mul _).symm⟩
  obtain ⟨t,ht⟩ := hm
  exact ⟨t,fun z hz => ht ⟨z,hz⟩⟩

end OrderedPhases.Translation
