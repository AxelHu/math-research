import KleinGame.Sector

/-!
# Splitting the commutator by rank-nullity
-/

noncomputable section
namespace KleinGame.Lower

open Module Complex

variable {V : Type} [AddCommGroup V] [Module ℂ V]

private theorem eig_range (C : End ℂ V) (h : C * C = -1) :
    LinearMap.range (C - I • (1 : End ℂ V)) = C.eigenspace (-I) := by
  let F := C - I • (1 : End ℂ V)
  have hf (x : V) : F x = C x - I • x := rfl
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    rw [End.mem_eigenspace_iff]
    change C (F x) = (-I) • F x
    have hs : C (C x) = -x := by
      change (C * C) x = _
      rw [h]
      rfl
    rw [hf, map_sub, map_smul, hs, neg_smul, smul_sub, smul_smul,
      I_mul_I, neg_one_smul, neg_sub]
  intro x hx
  rw [End.mem_eigenspace_iff] at hx
  have hn : -I - I ≠ 0 := sub_ne_zero.mpr fun he => by
    have hi := congrArg im he
    norm_num at hi
  refine ⟨(-I-I)⁻¹ • x, ?_⟩
  change F _ = x
  rw [map_smul, hf, hx, ← sub_smul, inv_smul_smul₀ hn]

theorem central_dimension [FiniteDimensional ℂ V] (A B C : End ℂ V)
    (ha : Function.Injective A) (hb : Function.Injective B)
    (hc : Commute C A) (hd : Commute C B) (he : A * B = C * (B * A))
    (hf : C * C = -1) : 4 ∣ finrank ℂ V := by
  have hker : LinearMap.ker (C - I • (1 : End ℂ V)) = C.eigenspace I := by
    ext x
    rw [LinearMap.mem_ker, End.mem_eigenspace_iff]
    exact sub_eq_zero
  rw [← LinearMap.finrank_range_add_finrank_ker (C - I • (1 : End ℂ V)), hker,
    eig_range C hf]
  exact dvd_add (sector A B C ha hb hc hd he (by rw [neg_sq, I_sq]))
    (sector A B C ha hb hc hd he I_sq)

end KleinGame.Lower
