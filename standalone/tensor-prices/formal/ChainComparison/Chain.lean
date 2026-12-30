module
public import ChainComparison.Decomposition

/-!
# Shared normal form of a finite chain in three layers
-/

@[expose] public section

namespace PhasePrices.ChainComparison
noncomputable section

namespace Triple
variable {R k I J : Type*} [CommRing R] [Field k]


variable {α : Type*} [LinearOrder α]

structure Nested (P : α → Step I k) : Prop where
  first : Monotone (fun i => (P i).U)
  second : Monotone (fun i => (P i).V)
  third : Monotone (fun i => (P i).W)
  shared : ∀ i j, (P i).L = (P j).L

variable (D : RingData R k) {P : Step I k}

lemma Nested.mono {C : α → Step I k} (h : Nested C) : Monotone (fun i => test D (C i)) := by
  rintro i j hij _ ⟨a,ha,b,hb,c,hc,rfl⟩
  rw [h.shared i j] at hc
  exact in_test (coord_mono (h.first hij) ha) (coord_mono (h.second hij) hb) (h.third hij hc)

lemma test_layers : layer D 0 (test D P) = coord k P.U ∧
    layer D 1 (test D P) = coord k P.V ∧ layer D 2 (test D P) = P.W := by
  refine ⟨le_antisymm ?_ ?_,le_antisymm ?_ ?_,le_antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact first_residue (D := D) (P := P) (b := 0) (c := 0) (by simpa [pack] using hx)
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := bar_lift D hu
    exact ⟨x,by simpa using pure_first (P := P) D hx,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact second_residue (D := D) (P := P) (c := 0)
      (coord R P.U).zero_mem (by simpa [pack] using hx)
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := bar_lift D hu
    obtain ⟨c,_,hc⟩ := middle_lift (P := P) D hx
    refine ⟨x + D.π • c,?_,by simp⟩
    rw [pow_one,smul_add,smul_smul,← sq]
    simpa [pack] using hc
  · rintro _ ⟨x,hx,rfl⟩
    exact pure_last.mp hx
  · intro u hu
    obtain ⟨x,rfl⟩ := bar_surj D u
    exact ⟨x,pure_last.mpr hu,rfl⟩

/-- Normal form for every finite nested input. The index set of
the coordinate space may change, but there is one ambient isomorphism. -/
theorem normal_form [Fintype α] [Fintype I] {Y : α → Submodule R (I → R)}
    (hY : Monotone Y) :
    ∃ S : Set (I → k), ∃ _ : Fintype S, ∃ A : (S → R) ≃ₗ[R] (I → R),
      ∃ C : α → Step S k, Nested C ∧
        ∀ i, (Y i).comap A.toLinearMap = test D (C i) := by
  obtain ⟨S,hS,A,U,V,hU,hV,h⟩ := prepare D hY
  let Y' := fun i => (Y i).comap A.toLinearMap
  have hy : Monotone Y' := fun _ _ hij => Submodule.comap_mono (hY hij)
  obtain ⟨Z,L,hz,hm⟩ := correction D hy (fun i => (h i).second)
  exact ⟨S,hS,A,fun i => (h i).step hz (hm i),
    ⟨hU,hV,(layer_mono D 2).comp hy,fun _ _ => rfl⟩,
    fun i => (h i).decompose hz (hm i)⟩

end Triple

end
end PhasePrices.ChainComparison
