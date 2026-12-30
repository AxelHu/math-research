module

public import OrderedPhases.Newton

@[expose] public section

/-!
# Dilation of the ambient group and restriction of universal words

Every element of the universal row group is a function on the whole
dual space. Rotation means dilating the input and applying the inverse
dilation to the output. A universal word is fixed by every rotation.
-/

namespace OrderedPhases.Translation

open SemidirectProduct

variable {p : ℕ}

def renumber (t : ZMod p) : Kernel (ZMod p) →* Kernel (ZMod p) :=
  FreeGroup.lift (fun s => symbol 0 (t*s.val))

theorem renumber_symbol (t s : ZMod p) : renumber t (symbol 0 s) = symbol 0 (t*s) := by
  by_cases h : s = 0
  · simp [h,symbol]
  rw [show symbol 0 s = FreeGroup.of ⟨s,h⟩ from dite_eq_right h]
  exact FreeGroup.lift_apply_of

def times (t : ZMod p) : Multiplicative (ZMod p) →* Multiplicative (ZMod p) where
  toFun g := Multiplicative.ofAdd (t*g.toAdd)
  map_one' := by simp
  map_mul' x y := by simp [mul_add]

def dilation (t : ZMod p) : Ambient (ZMod p) →* Ambient (ZMod p) :=
  SemidirectProduct.map (renumber t) (times t) (by
    intro g
    apply FreeGroup.ext_hom
    intro s
    rw [show FreeGroup.of s = symbol 0 s.val by simp [symbol,s.property]]
    change renumber t (twist g.toAdd (symbol 0 s.val)) =
      twist (t*g.toAdd) (renumber t (symbol 0 s.val))
    rw [twist_symbol,map_mul,map_inv,renumber_symbol,renumber_symbol,renumber_symbol,
      twist_symbol,mul_add])

theorem dilation_u (t s : ZMod p) : dilation t (u s) = u (t*s) := by
  rw [dilation,u,u,map_inl,renumber_symbol]

theorem dilation_comp (t s : ZMod p) (x : Ambient (ZMod p)) :
    dilation t (dilation s x) = dilation (t*s) x := by
  have he : (dilation t).comp (dilation s) = dilation (t*s) := by
    apply SemidirectProduct.hom_ext
    · apply FreeGroup.ext_hom
      intro i
      change dilation t (dilation s (inl (FreeGroup.of i))) = dilation (t*s) (inl (FreeGroup.of i))
      rw [show FreeGroup.of i = symbol 0 i.val by simp [symbol,i.property]]
      rw [← u,dilation_u,dilation_u,dilation_u,mul_assoc]
    apply MonoidHom.ext
    intro g
    simp only [MonoidHom.comp_apply,dilation,map_inr]
    change inr (Multiplicative.ofAdd (t*(s*g.toAdd))) = inr (Multiplicative.ofAdd (t*s*g.toAdd))
    rw [mul_assoc]
  exact DFunLike.congr_fun he x

variable {X J : Type*} [AddGroup X]

abbrev Dual (X : Type*) [AddGroup X] (p : ℕ) := X →+ ZMod p
abbrev Functions (X : Type*) [AddGroup X] (p : ℕ) := Dual X p → Ambient (ZMod p)
abbrev universal (X : Type*) [AddGroup X] (p : ℕ) := H (id : Dual X p → Dual X p)

def scale (t : ZMod p) (ℓ : Dual X p) : Dual X p where
  toFun x := t * ℓ x
  map_zero' := by simp
  map_add' x y := by simp [mul_add]

def rotate (t : (ZMod p)ˣ) : Functions X p →* Functions X p where
  toFun F ℓ := dilation (↑t⁻¹) (F (scale t ℓ))
  map_one' := by funext ℓ; exact map_one _
  map_mul' F G := by funext ℓ; simp

theorem fixed_word (t : (ZMod p)ˣ) {g : Functions X p} (h : g ∈ universal X p) :
    rotate t g = g := by
  obtain ⟨w,rfl⟩ := h
  rw [map_readWord]
  congr 1
  funext x ℓ
  change dilation (↑t⁻¹) (u ((t : ZMod p) * ℓ x)) = u (ℓ x)
  rw [dilation_u,← mul_assoc,Units.inv_mul,one_mul]

def restrict (R : J → Dual X p) : Functions X p →* (J → Ambient (ZMod p)) where
  toFun F := F ∘ R
  map_one' := rfl
  map_mul' _ _ := rfl

theorem restrict_word (R : J → Dual X p) (w : Word X) :
    restrict R (readWord (code (inputs id) u) w) = readWord (code (inputs R) u) w := by
  rw [map_readWord]
  rfl

theorem restrict_image (R : J → Dual X p) : (universal X p).map (restrict R) = H R := by
  apply le_antisymm
  · rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
    exact ⟨w,(restrict_word R w).symm⟩
  rintro _ ⟨w,rfl⟩
  exact ⟨_,readWord_mem _ w,restrict_word R w⟩

theorem restrict_derived (R : J → Dual X p) {C : Functions X p}
    (h : C ∈ ⁅universal X p,universal X p⁆) : restrict R C ∈ ⁅H R,H R⁆ := by
  rw [← restrict_image R,← Subgroup.map_commutator]
  exact Subgroup.mem_map_of_mem _ h

end OrderedPhases.Translation
