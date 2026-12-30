module

public import PriceInfinite.Primary

/-! A translation-invariant saturated lattice of integral relations
projects onto the full integers at every site as soon as it is nonzero. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra

variable {G H A : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup A]
variable {ι : Type*} {L : ι → G →+ H} {f : G → A}

/-- A relation with all its integral coefficients divisible by a nonzero
integer may be divided inside the same observation kernel. -/
theorem divide_balanced {x : Table ℤ G} (hx : ∀ i, push ℤ (L i) x = 0)
    {c : ℤ} (hc : c ≠ 0) (hd : ∀ a, c ∣ x.coeff a) :
    ∃ y : Table ℤ G, (∀ i, push ℤ (L i) y = 0) ∧
      ∀ a, y.coeff a = x.coeff a / c := by
  let y : Table ℤ G := ofCoeff (x.coeff.mapRange (fun v => v / c) (by simp))
  have he : c • y = x := by
    apply AddMonoidAlgebra.ext
    ext a
    rw [coeff_smul,smul_apply,zsmul_eq_mul]
    exact Int.mul_ediv_cancel' (hd a)
  refine ⟨y,fun i => ?_,fun _ => rfl⟩
  have hz := hx i
  rw [← he,map_zsmul] at hz
  exact (smul_eq_zero.mp hz).resolve_left hc

/-- Unit coefficient at an arbitrary prescribed point. Neither the
input group nor the list of observations needs to be finite here. -/
theorem balanced_unit (hn : ∃ x : Table ℤ G, (∀ i, push ℤ (L i) x = 0) ∧ x ≠ 0) (b : G) :
    ∃ y : Table ℤ G, (∀ i, push ℤ (L i) y = 0) ∧ y.coeff b = 1 := by
  let e : Table ℤ G →+ ℤ := AddMonoidHom.mk' (fun x => x.coeff b)
    (by intro x y; rw [coeff_add,add_apply])
  let W := (observe L).ker.toAddSubgroup.map e
  obtain ⟨c,hc⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq W).mp inferInstance
  have hd (x : Table ℤ G) (hx : ∀ i, push ℤ (L i) x = 0) (a : G) : c ∣ x.coeff a := by
    rw [← Int.mem_zmultiples_iff,hc]
    refine AddSubgroup.mem_map.mpr ⟨pt ℤ (b-a) * x,?_,?_⟩
    · apply LinearMap.mem_ker.mpr
      funext i
      rw [observe_apply,map_mul,hx,mul_zero]
      rfl
    · change (single (b-a) 1 * x).coeff b = x.coeff a
      rw [coeff_single_mul_apply,one_mul,show -(b-a)+b = a by abel]
  have hnz : c ≠ 0 := by
    rintro rfl
    obtain ⟨x,hx,hne⟩ := hn
    apply hne
    apply AddMonoidAlgebra.ext
    ext a
    simpa using hd x hx a
  obtain ⟨x,hx,he⟩ := AddSubgroup.mem_map.mp (show c ∈ W from hc ▸ AddSubgroup.mem_zmultiples c)
  have hb (i : ι) : push ℤ (L i) x = 0 := congrFun (LinearMap.mem_ker.mp hx) i
  obtain ⟨y,hy,hxy⟩ := divide_balanced hb hnz (hd x hb)
  exact ⟨y,hy,by rw [hxy,show x.coeff b = c from he,Int.ediv_self hnz]⟩

variable [Fintype ι]

/-- A single nonlocal function forces the preceding conclusion at every site. -/
theorem balanced_unit_of_nonlocal [IsDivisibleBy A ℕ] (hn : ¬ Local L f) (b : G) :
    ∃ y : Table ℤ G, (∀ i, push ℤ (L i) y = 0) ∧ y.coeff b = 1 := by
  apply balanced_unit _ b
  by_contra! h
  apply hn
  exact local_of_kills fun x hx => by rw [h x hx,map_zero]

end PhasePrices.Polar
