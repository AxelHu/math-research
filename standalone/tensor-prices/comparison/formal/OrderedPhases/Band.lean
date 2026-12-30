module

public import OrderedPhases.Dilation

@[expose] public section

/-!
# A concrete class of functions on the dual

This subgroup is deliberately defined by its generators, independently
of any particular list of readouts. Only the exact binomial atoms of
the normalized letter and their rotations are required. A polynomial
approximation hypothesis on this class will suffice for the iteration.
-/

namespace OrderedPhases.Translation

open SemidirectProduct

variable {p : ℕ} {X : Type*} [AddGroup X]

theorem dilation_one (x : Ambient (ZMod p)) : dilation 1 x = x := by
  have h : dilation (1 : ZMod p) = MonoidHom.id _ := by
    apply SemidirectProduct.hom_ext
    · apply FreeGroup.ext_hom
      intro i
      rw [MonoidHom.comp_apply,MonoidHom.comp_apply,MonoidHom.id_apply,
        show FreeGroup.of i = symbol 0 i.val by simp [symbol,i.property],← u,dilation_u,one_mul]
    apply MonoidHom.ext
    intro g
    change dilation 1 (inr g) = inr g
    rw [dilation,map_inr]
    change inr (Multiplicative.ofAdd (1*g.toAdd)) = inr g
    rw [one_mul]
    rfl
  rw [h]
  rfl

theorem rotate_one (F : Functions X p) : rotate 1 F = F := by
  funext ℓ
  have he : scale (1 : ZMod p) ℓ = ℓ := by ext; simp [scale]
  change dilation _ (F (scale _ _)) = _
  rw [inv_one,Units.val_one,he,dilation_one]

theorem rotate_comp (s t : (ZMod p)ˣ) (F : Functions X p) :
    rotate s (rotate t F) = rotate (t*s) F := by
  funext ℓ
  have he : scale (↑t) (scale (↑s) ℓ) = scale (↑(t*s)) ℓ := by
    ext
    simp [scale,mul_assoc]
  change dilation (↑s⁻¹) (dilation (↑t⁻¹) (F (scale (↑t) (scale (↑s) ℓ)))) =
    dilation (↑(t*s)⁻¹) (F (scale (↑(t*s)) ℓ))
  rw [dilation_comp,he,mul_inv_rev,Units.val_mul,Units.val_mul]

def letter (s : ZMod p) : N (ZMod p) := ⟨u s,u_mem s⟩

abbrev Piece (p : ℕ) := ℕ × N (ZMod p)

def basisRow (d : Piece p) (x : X) : Functions X p :=
  fun ℓ => (N (ZMod p)).subtype (Newton.atom d (ℓ x))

def band (X : Type*) [AddGroup X] (p : ℕ) : Subgroup (Functions X p) :=
  Subgroup.closure {F | ∃ d ∈ Newton.terms (letter (p := p)), ∃ x : X,
    ∃ t : (ZMod p)ˣ, F = rotate t (basisRow d x)}

theorem band_rotate (t : (ZMod p)ˣ) {F : Functions X p} (h : F ∈ band X p) :
    rotate t F ∈ band X p := by
  suffices band X p ≤ (band X p).comap (rotate t) from this h
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨d,hd,x,s,rfl⟩
  exact Subgroup.subset_closure ⟨d,hd,x,s*t,rotate_comp t s _⟩

theorem basis_mem {d : Piece p} (hd : d ∈ Newton.terms letter) (x : X) :
    basisRow d x ∈ band X p :=
  Subgroup.subset_closure ⟨d,hd,x,1,(rotate_one _).symm⟩

variable [NeZero p]

theorem row_prod (x : X) :
    ((Newton.terms (letter (p := p))).map fun d => basisRow d x).prod =
      code (inputs id) u x := by
  funext ℓ
  have he := congrArg ((N (ZMod p)).subtype)
    (congrFun (Newton.atom_prod letter ℓ) x)
  simpa only [Pi.list_prod_apply,map_list_prod,List.map_map,Function.comp_def,
    basisRow,code,inputs,id_eq,letter,Subgroup.subtype_apply] using he

theorem universal_le : universal X p ≤ band X p := by
  apply image_le
  intro x
  rw [← row_prod (p := p)]
  apply Subgroup.list_prod_mem
  intro g hg
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hg
  exact basis_mem hd x

end OrderedPhases.Translation
