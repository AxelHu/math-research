module

public import PhaseRigidity.Reconstruct

@[expose] public section

/-!
# The defect on a pair of slots

The residual phase has a matrix-valued polarization. Its two summands
are the identity and the product of the two component matrices, each
weighted by a scalar read off the original polar forms.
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
variable [DecidableEq V]

/-- Restrict to the indicated component. -/
def innerPhase (v : V) := q.pull (LinearMap.single (ZMod p) X v)

/-- The polar block, defined also on the diagonal. -/
def block (v w : V) (x : X v) (y : X w) :=
  q.form (Pi.single v x) (Pi.single w y)

theorem block_self (v : V) (x y : X v) :
    block q v v x y = (innerPhase q v).form x y := rfl

variable [Fintype I] [DecidableEq I] (U : V → Matrix I I (ZMod p))

def residual := (q.copies I).diff ((r.copies I).pull (act X U))

omit [DecidableEq V] [DecidableEq I] in
theorem residual_value (z : I → ∀ v, X v) :
    (residual q r U).value z = (∑ i, q.value (z i)) - ∑ i, r.value (act X U z i) := rfl

theorem copies_slot (v w : V) (i j : I) (x : X v) (y : X w) :
    (q.copies I).form (slot X v i x) (slot X w j y) =
      (1 : Matrix I I (ZMod p)) i j * block q v w x y := by
  rw [Phase.copies_form,Finset.sum_eq_single i]
  · by_cases he : i = j
    · subst j
      simp [block,slot]
    simp [slot,he]
  · intro a _ ha
    simp [slot,Pi.single_eq_of_ne ha]
  · simp

theorem act_form (v w : V) (i j : I) (x : X v) (y : X w) :
    (r.copies I).form (act X U (slot X v i x)) (act X U (slot X w j y)) =
      ((U v).transpose * U w) i j * block r v w x y := by
  rw [Phase.copies_form,Matrix.mul_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [act_slot,map_smul,LinearMap.smul_apply,smul_eq_mul,transpose_apply,block]
  ring

theorem residual_slot (v w : V) (i j : I) (x : X v) (y : X w) :
    polar (residual q r U).value (slot X v i x) (slot X w j y) =
      ι ((1 : Matrix I I (ZMod p)) i j * block q v w x y -
        ((U v).transpose * U w) i j * block r v w x y) := by
  rw [Phase.eval,← copies_slot,← act_form]
  rfl

section Tests

variable [∀ v, Fintype (X v)]

/-- Diagonal labels are integral tests and off-diagonal labels are pairs
of vectors. The propositional witnesses exclude irrelevant labels. -/
abbrev Label (v w : V) :=
  (PLift (v = w) × Phase.Index (L v)) ⊕ (PLift (v ≠ w) × X v × X w)

def signature (v w : V) : Label L v w → ZMod p
  | .inl (_,z) => (innerPhase q v).coordinates (L v) z
  | .inr (_,x,y) => block q v w x y

def phaseData : Blocks V (ZMod p) (Label L) where
  source := signature L q
  target := signature L r

variable [IsDivisibleBy A ℕ] [∀ v, Fintype (J v)]

theorem ratio_loop (hi : Function.Injective ι) (hs : Separates L) (v : V) (a : (ZMod p)ˣ) :
    (phaseData L q r).Ratio v v a ↔ Factors (readout (L v)) (fun x =>
      (innerPhase q v).value x - (a : ZMod p).val • (innerPhase r v).value x) := by
  rw [Phase.ratio_iff _ _ _ hi (hs v)]
  constructor
  · exact fun h z => h (.inl (⟨rfl⟩,z))
  intro h t
  rcases t with ⟨_,z⟩ | ⟨hne,_⟩
  · exact h z
  exact (hne.down rfl).elim

omit [IsDivisibleBy A ℕ] [∀ v, Fintype (J v)] in
theorem ratio_edge {v w : V} (hvw : v ≠ w) (a : (ZMod p)ˣ) :
    (phaseData L q r).Ratio v w a ↔
      ∀ x y, block q v w x y = (a : ZMod p) * block r v w x y := by
  refine ⟨fun h x y => h (.inr (⟨hvw⟩,x,y)),fun h t => ?_⟩
  rcases t with ⟨he,_⟩ | ⟨_,x,y⟩
  · exact (hvw he.down).elim
  exact h x y

end Tests

end PhaseRigidity
