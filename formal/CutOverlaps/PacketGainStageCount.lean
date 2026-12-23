import CutOverlaps.PacketGainStageClass

/-! A conditional separation hypothesis controls the total alphabet
through its original length. No estimate on stopping-time tails
or minimal probabilities is required. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}


namespace Stage

abbrev VariableWords (G : Generators σ) (n : ℕ) :=
  (i : Fin (n+1)) × Scale.Support G.family.system i.val

theorem variable_size (G : Generators σ) (n : ℕ) :
    Fintype.card (VariableWords G n) ≤ 2^n * G.family.system.letters.card^n := by
  have one : 1 ≤ G.family.system.letters.card := by
    haveI := Scale.support_nonempty G.family.system 1
    have positive := Fintype.card_pos (α := Scale.Support G.family.system 1)
    rw [Fintype.card_coe] at positive
    simpa using positive.trans_le (G.family.system.maps_card 1)
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Fin (n+1), G.family.system.letters.card^n := by
      apply Finset.sum_le_sum
      intro i _
      rw [Fintype.card_coe]
      exact (G.family.system.maps_card i.val).trans (Nat.pow_le_pow_right one (Nat.le_of_lt_succ i.isLt))
    _ = (n+1)*G.family.system.letters.card^n := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self)

variable {Z X : Type} [Fintype Z] [Nonempty Z] [Fintype X] [Nonempty X]
    {M : Z → Piece G} {p : Z → X} {b : ℕ} {τ : ℝ}

omit [Nonempty Z] [Nonempty X] in
theorem class_size (separate : DisjointClass M p) (short : ∀ z, (M z).length ≤ n) :
    Fintype.card Z ≤ Fintype.card X * (2^n * G.family.system.letters.card^n) := by
  let code : Z → X × VariableWords G n :=
    fun z => (p z,⟨⟨(M z).length,Nat.lt_succ_of_le (short z)⟩,(M z).value⟩)
  have inj : Function.Injective code := by
    intro z z' eq
    have ee : (M z).value.val = (M z').value.val :=
      congrArg (fun v : X × VariableWords G n => v.2.2.val) eq
    exact separate z z' (congrArg Prod.fst eq) 0 0 (by rw [Piece.act,Piece.act,ee])
  have card := Fintype.card_le_of_injective code inj
  rw [Fintype.card_prod] at card
  exact card.trans (Nat.mul_le_mul_left _ (variable_size G n))

theorem class_count (d : Piece G) (separate : DisjointClass M p)
    (short : ∀ z, ((M z).join d).length ≤ b*n)
    (small : count X ≤ τ*n) : count Z ≤ (τ + (1+letterCost G)*b)*n := by
  have raw : ∀ z, (M z).length ≤ b*n :=
    fun z => (Nat.le_add_right _ d.length).trans (short z)
  have up : (Fintype.card Z:ℝ) ≤ (Fintype.card X:ℝ) *
      (2^(b*n) * (G.family.system.letters.card:ℝ)^(b*n)) := by
    exact_mod_cast class_size separate raw
  have one : 0 < ((G.family.system.letters.card:ℕ):ℝ) := by
    haveI := Scale.support_nonempty G.family.system 1
    have positive := Fintype.card_pos (α := Scale.Support G.family.system 1)
    rw [Fintype.card_coe] at positive
    have pos : 0 < G.family.system.letters.card := by
      simpa using positive.trans_le (G.family.system.maps_card 1)
    exact_mod_cast pos
  have le := Real.log_le_log (by positivity) up
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Nat.cast_mul] at le
  unfold count at small ⊢
  unfold letterCost
  apply (div_le_div_of_nonneg_right le Pressure.log_two_pos.le).trans
  rw [add_div]
  refine (add_le_add small le_rfl).trans_eq ?_
  have pos := Pressure.log_two_pos
  field_simp

end Stage
end DistinctPressure.PacketGain
