import OrbitImages.Flags.Optimal

/-! Specialization to the real subspace lattice. The symmetry family
may be infinite. No compactness assumption on that family is used. -/

noncomputable section
open Module

namespace OrbitFlags

variable (E : Type*) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

def subrank : Rank (Submodule ℝ E) where
  val V := finrank ℝ V
  strict _ _ h := Submodule.finrank_lt_finrank_of_lt h
  modular x y := by rw [add_comm, Submodule.finrank_sup_add_finrank_inf_eq]

variable {E} {ι : Type*}

theorem subrank_zero : (subrank E).val ⊥ = 0 := finrank_bot ℝ E

theorem subrank_top : (subrank E).val ⊤ = finrank ℝ E := finrank_top ℝ E

def action (U : ι → E →ₗ[ℝ] E) (hU : ∀ i, Function.Injective (U i)) :
    Sym (subrank E) ι where
  act i x := x.map (U i)
  mono _ _ _ h := Submodule.map_mono h
  preserve i x := (Submodule.equivMapOfInjective (U i) (hU i) x).finrank_eq.symm

theorem action_meet (U : ι → E →ₗ[ℝ] E) (hU : ∀ i, Function.Injective (U i)) :
    (action U hU).PreservesMeets := fun i _ _ => Submodule.map_inf (U i) (hU i)

theorem action_fixed (U : ι → E →ₗ[ℝ] E) (hU : ∀ i, Function.Injective (U i))
    (A : Submodule ℝ E) : (action U hU).Fixed A ↔ ∀ i, A.map (U i) = A := Iff.rfl

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

theorem rank_le (P : E →ₗ[ℝ] F) : (finrank ℝ P.range : ℝ) ≤ (subrank E).dim ⊤ := by
  unfold Rank.dim
  rw [subrank_top]
  exact_mod_cast P.finrank_range_le

theorem flag_rank (U : ι → E →ₗ[ℝ] E) (hU : ∀ i, Function.Injective (U i))
    (P : E →ₗ[ℝ] F) (V : Submodule ℝ E) :
    Test (action U hU) V (finrank ℝ P.range) (finrank ℝ (V.map P)) ↔
    ∀ f, Admissible (action U hU) f → f ⊤ = finrank ℝ P.range → f V ≤ finrank ℝ (V.map P) :=
  test_iff_admissible (action_meet U hU) subrank_zero (Nat.cast_nonneg _) (rank_le P)

theorem one_chain (U : ι → E →ₗ[ℝ] E) (hU : ∀ i, Function.Injective (U i))
    (V : Submodule ℝ E) :
    let s := action U hU
    {X | Vertex s V X}.Finite ∧ {X | Vertex s V X}.ncard ≤ finrank ℝ E + 1 ∧
    (∀ X Y, Vertex s V X → Vertex s V Y → X ≤ Y ∨ Y ≤ X) ∧
    ∀ k : ℝ, 0 ≤ k → k ≤ finrank ℝ E →
      ∃ A B, Bracket s V k A B ∧
        (∀ d, Test s V k d ↔ pair (subrank E) A B k V ≤ d) ∧
        Admissible s (pair (subrank E) A B k) ∧ pair (subrank E) A B k ⊤ = k ∧
        ∀ f, Admissible s f → f ⊤ = k → f V ≤ pair (subrank E) A B k V := by
  let s := action U hU
  obtain ⟨hf,hc⟩ := vertex_count s V
  rw [subrank_top] at hc
  refine ⟨hf,hc,fun _ _ hx hy => comparable hx hy,?_⟩
  intro k hk hk'
  have htop : k ≤ (subrank E).dim ⊤ := by rwa [Rank.dim,subrank_top]
  obtain ⟨A,B,hb,ht⟩ := opt_bracket s V subrank_zero hk htop
  have hm : s.PreservesMeets := action_meet _ _
  exact ⟨A,B,hb,fun _ => hb.criterion subrank_zero,
    pair_admissible hm subrank_zero hb.left hb.right hb.low hb.high, pair_total hb.low hb.high,
    (test_iff_admissible hm subrank_zero (pair_nonneg V hb.toAcross) htop).1 ht⟩

end OrbitFlags
