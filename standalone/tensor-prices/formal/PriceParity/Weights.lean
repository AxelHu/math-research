module
public import PriceParity.ProbeProduct

@[expose] public section

/-!
# The constrained counts separate the quadratic remainders

Each count descends to an everywhere positive, multiplicative function
on actual phase classes. Matching at a positive power cancels the
nonlinear contributions in the positive integers.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

def weight (q : Code K I) (s : Set (Defect q)) (x : States L) : ℕ :=
  Quotient.liftOn x (fun a => probes L q a s) (fun _ _ h => probes_affine h)

variable (q : Code K I) (s : Set (Defect q))

lemma weight_pos (x : States L) : 0 < weight q s x := by
  induction x using state_induction with
  | h a => exact probes_pos L q a s

lemma weight_add (x y : States L) : weight q s (x+y) = weight q s x * weight q s y := by
  induction x using state_induction with
  | h a =>
    induction y using state_induction with
    | h b => exact probes_mul L q a b s

lemma weight_zero (L : J → I → K) : weight q s (0 : States L) = 1 := by
  have hh := weight_add q s (0 : States L) 0
  rw [zero_add] at hh
  exact Nat.mul_left_cancel (weight_pos q s (0 : States L))
    (hh.symm.trans (Nat.mul_one _).symm)

lemma weight_copies (m : ℕ) (x : States L) : weight q s (m • x) = weight q s x ^ m := by
  induction m with
  | zero => rw [zero_smul,weight_zero,pow_zero]
  | succ m ih => rw [succ_nsmul,weight_add,ih,pow_succ]

lemma weight_sum {A : Type} (u : Finset A) (f : A → Code K I) :
    weight q s (∑ i ∈ u, code L (f i)) = ∏ i ∈ u, probes L q (f i) s := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty,weight_zero]
  | @insert i u hi ih =>
    rw [sum_insert hi,weight_add,ih,prod_insert hi]
    rfl

lemma Presentation.weight_formula {x : States L} (p : Presentation x) (m : ℕ) :
    weight q s (m • x) = probes L q p.quad s ^ m *
      ∏ i : Fin m × p.indices, probes L q (p.part i.2) s := by
  conv_lhs => rw [p.total,weight_copies,weight_add,weight_sum,mul_pow]
  rw [Fintype.prod_prod_type]
  change _ = probes L q p.quad s ^ m *
    ∏ _ : Fin m, ∏ i, probes L q (p.part i) s
  rw [prod_const,card_univ,Fintype.card_fin]
  rfl

theorem remainder_counts {x y : States L} {p : Presentation x} {r : Presentation y}
    (hp : p.prepared) (hr : r.prepared) {m : ℕ} (hm : 0 < m)
    (h : m • x = m • y) :
    probes L q p.quad s = probes L q r.quad s := by
  obtain ⟨σ,hσ⟩ := power_bijection hp hr h
  have hs := Fintype.prod_equiv σ
    (fun i => probes L q (p.part i.2) s)
    (fun i => probes L q (r.part i.2) s) (fun i => probes_match (hσ i))
  have hw := congrArg (weight q s) h
  rw [p.weight_formula,r.weight_formula,hs] at hw
  apply (Nat.pow_left_inj hm.ne').mp
  exact Nat.mul_right_cancel (prod_pos fun i _ => probes_pos L q (r.part i.2) s) hw


end
end PhasePrices.Parity
