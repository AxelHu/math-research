module

public import PhaseRigidity.Gram

@[expose] public section

/-!
# Complete parity classification for arbitrary weighted graphs

Every positive dimension is feasible, precisely the even dimensions
are feasible, or no positive dimension is feasible. The scalar criterion
is a separate square test at the roots of odd closed walks.
-/

namespace PhaseRigidity.Graph

open Matrix

variable {V F I : Type*} [Field F] [Fintype I] [DecidableEq I]
variable {G : Graph V Fˣ} {U : V → Matrix I I F}

theorem Exact.odd_gram (h : G.Exact U) {x y n r a}
    (hw : G.pairs.Walk x y n r) (he : G.edge y x a) : Gram (U x) (a/r) := by
  have h₁ := h.edge (G.symm he)
  rw [h.transport hw,Matrix.mul_smul] at h₁
  rw [Gram,Units.val_div_eq_div_val,div_eq_inv_mul,← smul_smul,← h₁,
    inv_smul_smul₀ r.ne_zero]

theorem Exact.oddSquare (h : G.Exact U) (ho : Odd (Fintype.card I)) :
    G.OddSquare :=
  fun _ _ _ _ _ hw he => (h.odd_gram hw he).square ho

theorem Scalar.solves {s : V → Fˣ} (h : G.Scalar s) (I : Type*)
    [Fintype I] [DecidableEq I] : G.Solves I := by
  refine ⟨fun x => (s x : F) • (1 : Matrix I I F),
    fun x => unit_scaled (s x).ne_zero isUnit_one,?_⟩
  intro x y a he
  rw [h he,Units.val_mul,transpose_smul,transpose_one,Matrix.smul_mul,
    one_mul,smul_smul]

theorem Normal.solves {b ρ : V → Fˣ} (h : G.Normal b ρ)
    (blocks : ∀ a : Fˣ, ∃ A : Matrix I I F, Gram A a) : G.Solves I := by
  choose M hM using blocks
  refine ⟨fun x => (b x : F) • M (ρ x),
    fun x => unit_scaled (b x).ne_zero (hM _).unit,?_⟩
  intro x y a he
  rw [(h he).1,← (h he).2,Units.val_mul,Units.val_mul,transpose_smul,
    Matrix.smul_mul,Matrix.mul_smul,hM,smul_smul,smul_smul,mul_assoc]

variable [Fintype F]

theorem Balanced.solves_even (h : G.Balanced) (he : Even (Fintype.card I)) :
    G.Solves I := by
  obtain ⟨_,_,hn⟩ := balanced_iff_normal.mp h
  exact hn.solves (fun a => gram_even a he)

/-- Necessary and sufficient criterion in every positive dimension. -/
theorem solves_iff [Nonempty I] :
    G.Solves I ↔ G.Balanced ∧ (Even (Fintype.card I) ∨ G.OddSquare) := by
  constructor
  · rintro ⟨U,h⟩
    refine ⟨h.balanced,?_⟩
    rcases Nat.even_or_odd (Fintype.card I) with he | ho
    · exact Or.inl he
    · exact Or.inr (h.oddSquare ho)
  rintro ⟨h,he | ho⟩
  · exact h.solves_even he
  obtain ⟨_,hs⟩ := scalar_iff.mpr ⟨h,ho⟩
  exact hs.solves I

theorem solves_two_iff : G.Solves (Fin 2) ↔ G.Balanced := by
  rw [solves_iff]
  simp

theorem solves_one_iff : G.Solves (Fin 1) ↔ ∃ s, G.Scalar s := by
  rw [solves_iff,scalar_iff]
  simp

theorem solves_fin_iff {k : ℕ} (hk : 0 < k) :
    G.Solves (Fin k) ↔ G.Balanced ∧ (Even k ∨ G.OddSquare) := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  rw [solves_iff,Fintype.card_fin]

theorem Approx.two [Fintype V] {d : ℕ} (h : G.Approx U d)
    (hsmall : 2 * (2 * Fintype.card V - 1) * d < Fintype.card I) :
    G.Solves (Fin 2) := solves_two_iff.mpr (h.balanced hsmall)

theorem Solves.two [Nonempty I] (h : G.Solves I) : G.Solves (Fin 2) :=
  solves_two_iff.mpr (solves_iff.mp h).1

theorem char_two_square (hF : ringChar F = 2) (G : Graph V Fˣ) : G.OddSquare := by
  intro _ _ _ r a _ _
  let c := a/r
  obtain ⟨x,hx⟩ := FiniteField.isSquare_of_char_two hF (c : F)
  have hn : x ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hx
    exact c.ne_zero hx
  exact ⟨Units.mk0 x hn,Units.ext hx⟩

theorem char_two_iff [Nonempty I] (hF : ringChar F = 2) :
    G.Solves I ↔ G.Balanced := by
  rw [solves_iff]
  simp [char_two_square hF G]

end PhaseRigidity.Graph
