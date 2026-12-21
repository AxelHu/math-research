import CompactOrbit.RowTransport

/-!
# Finite pullback orbits are communicating

Positive words suffice. Even without choosing inverse letters, the
pullback by every word permutes the finite set of reachable row spaces.
-/

noncomputable section
namespace CompactOrbit.Blocks

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (b : Blocks I E)

def rowOrbit (Q : Submodule ℝ E) : Set (Submodule ℝ E) :=
  {P | ∃ (n : ℕ) (u : LetterWord I n), pullRow (b.wordLinear n u) Q = P}

theorem rowOrbit_self (Q : Submodule ℝ E) : Q ∈ b.rowOrbit Q :=
  ⟨0, Fin.elim0, pullRow_one Q⟩

omit [FiniteDimensional ℝ E] in
theorem wordLinear_mul {m n : ℕ} (u : LetterWord I m) (v : LetterWord I n) :
    ∃ w, b.wordLinear (n+m) w = b.wordLinear m u * b.wordLinear n v := by
  induction m with
  | zero => exact ⟨v, (one_mul (b.wordLinear n v)).symm⟩
  | succ m ih =>
    obtain ⟨w, hw⟩ := ih (Fin.tail u)
    refine ⟨joinLetter (u 0) w, ?_⟩
    change b.wordLinear (n+m+1) (joinLetter (u 0) w) = _
    rw [b.wordLinear_join, hw, wordLinear, mul_assoc]

theorem orbit_forward {Q P : Submodule ℝ E} (hp : P ∈ b.rowOrbit Q)
    (n : ℕ) (v : LetterWord I n) : pullRow (b.wordLinear n v) P ∈ b.rowOrbit Q := by
  obtain ⟨m, u, rfl⟩ := hp
  obtain ⟨w, hw⟩ := b.wordLinear_mul u v
  exact ⟨_, w, by rw [hw, pullRow_mul]⟩

theorem orbit_mono {Q P : Submodule ℝ E} (hp : P ∈ b.rowOrbit Q) :
    b.rowOrbit P ⊆ b.rowOrbit Q := by
  rintro _ ⟨n, v, rfl⟩
  exact b.orbit_forward hp n v

theorem orbit_reverse {Q P : Submodule ℝ E} (hf : (b.rowOrbit Q).Finite)
    (hp : P ∈ b.rowOrbit Q) : Q ∈ b.rowOrbit P := by
  haveI : Finite (b.rowOrbit P) := (hf.subset (b.orbit_mono hp)).to_subtype
  obtain ⟨n, u, hu⟩ := hp
  let T : b.rowOrbit P → b.rowOrbit P :=
    fun R => ⟨pullRow (b.wordLinear n u) R.val, b.orbit_forward R.property n u⟩
  have hi : Function.Injective T := by
    intro X Y h
    exact Subtype.ext (pullRow_injective (b.wordLinear n u) (congrArg Subtype.val h))
  obtain ⟨R, hR⟩ := Finite.surjective_of_injective hi ⟨P, b.rowOrbit_self P⟩
  have he : pullRow (b.wordLinear n u) R.val = P := congrArg Subtype.val hR
  have hq : R.val = Q := pullRow_injective _ (he.trans hu.symm)
  exact hq ▸ R.property

theorem orbit_communicates {Q P R : Submodule ℝ E} (hf : (b.rowOrbit Q).Finite)
    (hp : P ∈ b.rowOrbit Q) (hr : R ∈ b.rowOrbit Q) :
    ∃ (n : ℕ) (u : LetterWord I n), pullRow (b.wordLinear n u) P = R :=
  b.orbit_mono (b.orbit_reverse hf hp) hr

end CompactOrbit.Blocks
