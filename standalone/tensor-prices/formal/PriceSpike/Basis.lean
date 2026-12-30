module

public import PriceInfinite.Primary

/-! A basis of an elementary abelian group generates the integral
augmentation ideal. A repeated direction contributes one factor of p. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Spike

open PhasePrices.Polar AddMonoidAlgebra
open scoped Pointwise

variable {G ι : Type*} [AddCommGroup G] {p : ℕ} [hp : Fact p.Prime]
  [Module (ZMod p) G]

private theorem step_add_mem {I : Ideal (Table ℤ G)} {x y : G}
    (hx : step ℤ x ∈ I) (hy : step ℤ y ∈ I) : step ℤ (x+y) ∈ I := by
  have he : step ℤ (x+y) = step ℤ x * pt ℤ y + step ℤ y := by
    rw [step,pt_sum,step,step,sub_mul,one_mul]
    abel
  rw [he]
  exact add_mem (I.mul_mem_right _ hx) hy

/-- The basis directions suffice, including over the integers. -/
theorem basis_aug (b : Module.Basis ι (ZMod p) G) :
    aug ℤ G = Ideal.span (Set.range fun i => step ℤ (b i)) := by
  let I := Ideal.span (Set.range fun i => step ℤ (b i))
  have hz : step ℤ (0 : G) ∈ I := by simp [step]
  have hs (v : G) : step ℤ v ∈ I := by
    have hv : v ∈ Submodule.span (ZMod p) (Set.range b) := by rw [b.span_eq]; trivial
    refine Submodule.span_induction (p := fun x _ => step ℤ x ∈ I)
      ?_ hz (fun _ _ _ _ => step_add_mem) ?_ hv
    · rintro _ ⟨i,rfl⟩
      exact Ideal.subset_span ⟨i,rfl⟩
    intro c x _ hx
    have ht (n : ℕ) : step ℤ (n • x) ∈ I := by
      induction n with
      | zero => rwa [zero_smul]
      | succ n ih => rw [succ_nsmul]; exact step_add_mem ih hx
    rw [← ZMod.natCast_zmod_val c,Nat.cast_smul_eq_nsmul]
    exact ht _
  apply le_antisymm
  · intro x hx
    refine aug_ind (P := fun y => y ∈ I) (fun _ _ => add_mem) ?_ hs hx
    intro c z h
    rw [smul_unit]
    exact I.mul_mem_left _ h
  exact Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact step_mem _)

/-- The relevant generators in degree n are words of length n in these
basis differences. -/
theorem basis_power_le (b : Module.Basis ι (ZMod p) G)
    (I : Ideal (Table ℤ G)) (n : ℕ)
    (h : ∀ u : Fin n → ι, (∏ i, step ℤ (b (u i))) ∈ I) : aug ℤ G ^ n ≤ I := by
  let S := Set.range fun i => step ℤ (b i)
  have he (m : ℕ) : aug ℤ G ^ m = Ideal.span (S ^ m) := by
    induction m with
    | zero => rw [pow_zero,pow_zero,Ideal.one_eq_top]; exact Ideal.span_singleton_one.symm
    | succ m ih =>
      rw [pow_succ,ih,basis_aug b,Ideal.span_mul_span,pow_succ]
  rw [he]
  apply Ideal.span_le.mpr
  intro x hx
  obtain ⟨v,hv,rfl⟩ := Set.mem_pow_iff_prod.mp hx
  choose u hu using hv
  exact (Finset.prod_congr rfl (fun i _ => hu i) : (∏ i, step ℤ (b (u i))) = ∏ i, v i) ▸ h u

variable [Fintype G]

/-- The integral quotient is still in the augmentation ideal, since
the augmentation target has no p-torsion. -/
theorem step_prime (v : G) :
    ∃ y ∈ aug ℤ G, step ℤ v ^ p = p • y := by
  let _ : CharP (Table (ZMod p) G) p := by
    refine ⟨fun n => ?_⟩
    rw [← CharP.cast_eq_zero_iff (ZMod p) p]
    have h : (n : Table (ZMod p) G) = single 0 (n : ZMod p) := by
      rw [← mul_one (n : Table (ZMod p) G),← nsmul_eq_mul,
        ← Nat.cast_smul_eq_nsmul (ZMod p),one_def,smul_single',mul_one]
    rw [h]
    simp
  have hpt (n : ℕ) : pt (ZMod p) v ^ n = pt (ZMod p) (n • v) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,ih,succ_nsmul,pt_sum]
  have hv : p • v = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul]
  have hz : modTable G p (step ℤ v ^ p) = 0 := by
    rw [map_pow,step,map_sub,map_one,modTable,pt,mapRingHom_single,map_one,
      ← pt,sub_pow_char,hpt,hv,pt_zero,one_pow,sub_self]
  obtain ⟨y,hy⟩ := mod_dvd _ hz
  refine ⟨y,mem_aug.mpr ?_,hy⟩
  have h := congrArg (push ℤ (0 : G →+ G)) hy
  rw [map_pow,mem_aug.mp (step_mem v),zero_pow hp.out.ne_zero,map_nsmul] at h
  exact (smul_eq_zero.mp h.symm).resolve_left hp.out.ne_zero

end PhasePrices.Spike
