import IrregularPins.Hessian

/-! A common low-cost residue suffices for both stopping depths. Lengths can vary. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins


variable {X Θ F I U B : Type*} [Fintype X] [Fintype Θ]
  [Fintype F] [Fintype I] [Fintype U] [Fintype B]

structure Residue (F I : Type*) [Fintype F] [Fintype I]
    (ρ : Law X) (κ : Law Θ) (Q : Law (X × Θ)) (G : X × Θ → Prop)
    (Yd Yu : X × Θ → U) (Vd : Θ → B) (p s t N l C R A H L D : ℝ) where
  J : ℕ
  prior : X × Θ → F
  spatial : ℕ → X × Θ → I
  angle : ℕ → X × Θ → U
  pinCell : ℕ → X × Θ → B
  inside : ℕ → X × Θ → Prop
  stable : ℕ → X × Θ → Prop
  bad : ℕ → X × Θ → Prop
  row : Row Q J p l C Prod.fst spatial angle pinCell inside stable bad
  ends : Ends ρ κ G J prior spatial angle pinCell s t N R A H L
  cut : Cutoffs J Prod.fst angle pinCell Yd Yu (pin Vd) D

variable {ρ : Law X} {κ : Law Θ} {ν : Law (X × Θ)} {G : X × Θ → Prop}
  {Yd Yu : X × Θ → U} {Vd : Θ → B}
  {p s t N l C R A H L D K δ : ℝ}

def Residue.spent (r : Residue F I ρ κ ν G Yd Yu Vd p s t N l C R A H L D) :=
  ∑ i ∈ range r.J, omissions ν (r.inside i) (r.stable i) (r.bad i)

def Residue.cost (r : Residue F I ρ κ ν G Yd Yu Vd p s t N l C R A H L D) :=
  rowCost ν r.J p l C r.inside r.stable r.bad

theorem Residue.identity (r : Residue F I ρ κ ν G Yd Yu Vd p s t N l C R A H L D) :
    r.cost = (r.J:ℝ)*(p*l+2*C+2*log 2) + full p l C * r.spent := by
  unfold cost rowCost toll spent
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum]

/-- The error is in nats. δ bounds the average omissions, counting a
failed persistent-rank test twice. -/
def blockError (p N l C δ : ℝ) :=
  ((2*C+2*log 2+full p l C*δ)/l)*N

variable {ι : Type*} [Fintype ι] [Nonempty ι]
  (r : ι → Residue F I ρ κ ν G Yd Yu Vd p s t N l C R A H L D)

theorem cheapest (hp : 0 ≤ p) (hl : 0 < l) (hc : 0 ≤ C)
    (hd : (∑ i, ((r i).J:ℝ))*l ≤ Fintype.card ι * N)
    (ht : (∑ i, (r i).spent)*l ≤ Fintype.card ι * (δ*N)) :
    ∃ i, (r i).cost ≤ p*N + blockError p N l C δ := by
  have h₀ : 0 ≤ full p l C := by unfold full; positivity
  have h₁ : 0 ≤ p*l+2*C+2*log 2 := by
    have := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    positivity
  have h₂ : (∑ i, (r i).cost) ≤ Fintype.card ι * (p*N + blockError p N l C δ) := by
    simp only [Residue.identity,sum_add_distrib,← sum_mul,← mul_sum]
    apply le_of_mul_le_mul_right _ hl
    have he : blockError p N l C δ*l = (2*C+2*log 2+full p l C*δ)*N := by
      rw [blockError,mul_right_comm,div_mul_cancel₀ _ hl.ne']
    linarith only [mul_le_mul_of_nonneg_right hd h₁,mul_le_mul_of_nonneg_left ht h₀,
      congrArg (fun x : ℝ => (Fintype.card ι:ℝ)*x) he]
  by_contra! h
  have h₃ := sum_lt_sum_of_nonempty (univ_nonempty (α:=ι)) (fun i _ => h i)
  rw [sum_const,card_univ,nsmul_eq_mul] at h₃
  exact h₃.not_ge h₂

theorem averaged_hessian (P : Transfer ν (ρ.pair κ) G K R)
    (hp : 0 ≤ p) (hl : 0 < l) (hc : 0 ≤ C) (ha : 0 ≤ A) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hd : (∑ i, ((r i).J:ℝ))*l ≤ Fintype.card ι * N)
    (ht : (∑ i, (r i).spent)*l ≤ Fintype.card ι * (δ*N)) :
    PairBounds p s t (weight p) N (rowError (blockError p N l C δ) A K H L D)
      (h ν Yd) (h ν Yu) (v ν Yd Vd) := by
  obtain ⟨i,hi⟩ := cheapest r hp hl hc hd ht
  exact row_hessian P hp hl.le hc ha hL hD (r i).row (r i).ends (r i).cut hi

end IrregularPins
