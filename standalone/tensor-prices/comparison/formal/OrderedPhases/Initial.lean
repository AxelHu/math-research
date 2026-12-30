module

public import OrderedPhases.Band

@[expose] public section

/-!
# Initial correction on the full dual

The product of the separately read Newton atoms is trivial on the
cone by the integer incidence equations. At every other point its
image in the abelianization agrees with that of the original word.
-/

namespace OrderedPhases.Translation

variable {X J : Type*} [AddGroup X] {p : ℕ}

def initialFix (w : Word X) : Functions X p :=
  Newton.collect ((Newton.terms letter).map basisRow) w

theorem initialFix_mem (w : Word X) : initialFix (p := p) w ∈ band X p := by
  apply Subgroup.list_prod_mem
  intro g hg
  obtain ⟨_,hv,rfl⟩ := List.mem_map.mp hg
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hv
  exact image_le (fun x => basis_mem hd x) (readWord_mem _ w)

theorem initialFix_eval (w : Word X) (ℓ : Dual X p) :
    initialFix w ℓ = (N (ZMod p)).subtype
      (Newton.collect ((Newton.terms letter).map fun d x => Newton.atom d (ℓ x)) w) := by
  simp only [initialFix,Newton.collect,Pi.list_prod_apply,List.map_map,Function.comp_def,
    map_list_prod,map_readWord,read_apply,basisRow]

variable [NeZero p]

theorem initialFix_discrepancy (w : Word X) (ℓ : Dual X p) :
    (readWord (code (inputs id) u) w * (initialFix w)⁻¹ : Functions X p) ℓ ∈ ⁅N (ZMod p),N (ZMod p)⁆ := by
  have hd := Newton.discrepancy
    ((Newton.terms (letter (p := p))).map (fun d x => Newton.atom d (ℓ x))) w
  rw [Newton.atom_prod] at hd
  rw [← Subgroup.map_subtype_commutator,Pi.mul_apply,Pi.inv_apply,initialFix_eval]
  refine ⟨_,hd,?_⟩
  rw [map_mul,map_inv,map_readWord,read_apply]
  rfl

def cone (R : J → Dual X p) : Set (Dual X p) :=
  {ℓ | ∃ j, ∃ t : ZMod p, ℓ = scale t (R j)}

omit [NeZero p] in
theorem cone_mem (R : J → Dual X p) (j : J) : R j ∈ cone R := by
  refine ⟨j,1,?_⟩
  ext
  simp [scale]

omit [NeZero p] in
theorem cone_scale (R : J → Dual X p) {ℓ : Dual X p} (h : ℓ ∈ cone R) (t : ZMod p) :
    scale t ℓ ∈ cone R := by
  obtain ⟨j,s,rfl⟩ := h
  refine ⟨j,t*s,?_⟩
  ext
  simp [scale,mul_assoc]

omit [NeZero p] in
theorem cone_zero [Nonempty J] (R : J → Dual X p) : 0 ∈ cone R := by
  obtain ⟨j⟩ := ‹Nonempty J›
  exact ⟨j,0,by ext; simp [scale]⟩

variable [Fintype X] [DecidableEq X] (R : J → Dual X p)

theorem signed_cone {w : Word X} (h : count w ∈ relations (inputs R))
    {ℓ : Dual X p} (hℓ : ℓ ∈ cone R) (f : ZMod p → ℤ) :
    signed (fun x => f (ℓ x)) w = 0 := by
  obtain ⟨j,t,rfl⟩ := hℓ
  change eval (incidence (inputs R)) (count w) = 0 at h
  let g (s : ZMod p) := f (t*s)
  have he := congrArg (eval g) (congrFun h j)
  rw [← eval_count]
  simp only [eval_apply (incidence (inputs R)),Finset.sum_apply,Pi.smul_apply,map_sum,
    map_zsmul,incidence,eval_single,Pi.zero_apply,map_zero] at he
  simpa only [inputs,g,scale,
    AddMonoidHom.coe_mk,ZeroHom.coe_mk,eval_apply] using he

theorem initialFix_cone {w : Word X} (h : count w ∈ relations (inputs R))
    {ℓ : Dual X p} (hℓ : ℓ ∈ cone R) : initialFix w ℓ = 1 := by
  rw [initialFix_eval,← map_one (N (ZMod p)).subtype]
  apply congrArg
  apply List.prod_eq_one
  intro g hg
  obtain ⟨_,hv,rfl⟩ := List.mem_map.mp hg
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hv
  exact Newton.atom_exact d (signed_cone R h hℓ)

end OrderedPhases.Translation
