module

public import PhaseRigidity.Residual

@[expose] public section

/-!
# Exact classification of grouped componentwise linear comparisons

The only freedom left after the linear change on each component is an
arbitrary phase on each grouped column. No polynomial restriction is
imposed on these local phases.
-/

noncomputable section

namespace PhaseRigidity

open Matrix

variable {p : ℕ} [Fact p.Prime]
variable {V I : Type*} {J X : V → Type*}
variable [∀ v, AddCommGroup (X v)] [∀ v, Module (ZMod p) (X v)]
variable (L : ∀ v, J v → X v →ₗ[ZMod p] ZMod p)


variable {A : Type*} [AddCommGroup A] {ι : ZMod p →+ A}
variable (q r : Phase ι (∀ v, X v))
variable [DecidableEq V] [∀ v, Fintype (X v)]
variable [IsDivisibleBy A ℕ] [∀ v, Fintype (J v)]
variable [Fintype I] [DecidableEq I] (U : V → Matrix I I (ZMod p))

theorem slice_iff (hi : Function.Injective ι) (v : V) (i j : I) :
    Factors (pairs (readout (L v))) (fun t =>
      polar (residual q r U).value (slot X v i t.1) (slot X v j t.2)) ↔
    ∀ z, (1 : Matrix I I (ZMod p)) i j * (innerPhase q v).coordinates (L v) z =
      ((U v).transpose * U v) i j * (innerPhase r v).coordinates (L v) z := by
  simp only [residual_slot,block_self]
  rw [factors_iff_entry _ ι hi]
  refine forall_congr' fun z => ?_
  rw [entry_sub,sub_eq_zero]
  rfl

theorem slices_iff_equations (hi : Function.Injective ι) :
    Slices L (residual q r U) ↔ ∀ v w (a : Label L v w),
      signature L q v w a • (1 : Matrix I I (ZMod p)) =
      signature L r v w a • ((U v).transpose * U w) := by
  constructor
  · intro h v w a
    ext i j
    rw [Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm,mul_comm
      (signature L r v w a)]
    rcases a with ⟨⟨he⟩,z⟩ | ⟨⟨hne⟩,x,y⟩
    · subst w
      exact (slice_iff L q r U hi v i j).mp (h.internal v i j) z
    have hh := h.cross v w hne i j x y
    rw [residual_slot,← map_zero ι] at hh
    exact sub_eq_zero.mp (hi hh)
  intro h
  have hh (v w : V) (a : Label L v w) (i j : I) :
      (1 : Matrix I I (ZMod p)) i j * signature L q v w a =
        ((U v).transpose * U w) i j * signature L r v w a := by
    rw [mul_comm,mul_comm _ (signature L r v w a)]
    exact congrArg (fun M : Matrix I I (ZMod p) => M i j) (h v w a)
  constructor
  · intro v i j
    exact (slice_iff L q r U hi v i j).mpr (fun z => hh v v (.inl (⟨rfl⟩,z)) i j)
  intro v w hne i j x y
  rw [residual_slot,← map_zero ι]
  exact congrArg ι (sub_eq_zero.mpr (hh v w (.inr (⟨hne⟩,x,y)) i j))

variable [Fintype V]

theorem exact_iff_factors (hi : Function.Injective ι) (hs : Separates L) :
    (phaseData L q r).Exact U ↔
      (∀ v, IsUnit (U v)) ∧ Factors (columns L I) (residual q r U).value := by
  rw [factors_iff_slices hi hs,slices_iff_equations L q r U hi]
  exact ⟨fun h => ⟨h.unit,h.blocks⟩,fun h => ⟨h.1,h.2⟩⟩

/-- The comparison problem for aligned components and grouped copies. -/
def Compares (I : Type*) [Fintype I] [DecidableEq I] : Prop :=
  ∃ U : V → Matrix I I (ZMod p), (∀ v, IsUnit (U v)) ∧
    Factors (columns L I) (residual q r U).value

theorem compares_iff_solves (hi : Function.Injective ι) (hs : Separates L) :
    Compares L q r I ↔ (phaseData L q r).Solves I :=
  exists_congr fun U => (exact_iff_factors L q r U hi hs).symm

theorem compares_iff [Nonempty I] (hi : Function.Injective ι) (hs : Separates L) :
    Compares L q r I ↔ (phaseData L q r).Proportional ∧
      (phaseData L q r).graph.Balanced ∧
      (Even (Fintype.card I) ∨ (phaseData L q r).graph.OddSquare) := by
  rw [compares_iff_solves L q r hi hs,Blocks.solves_iff]

theorem compares_two_iff (hi : Function.Injective ι) (hs : Separates L) :
    Compares L q r (Fin 2) ↔
      (phaseData L q r).Proportional ∧ (phaseData L q r).graph.Balanced := by
  rw [compares_iff_solves L q r hi hs,Blocks.solves_two_iff]

theorem phase_rank_obstruction (hi : Function.Injective ι) (hs : Separates L)
    (hn : ¬ Compares L q r (Fin 2)) {d : ℕ} (ha : (phaseData L q r).Approx U d) :
    Fintype.card I ≤ 4 * Fintype.card V * d :=
  Blocks.rank_obstruction (mt (compares_iff_solves L q r hi hs).mpr hn) ha

end PhaseRigidity
