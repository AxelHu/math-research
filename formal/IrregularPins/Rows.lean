import IrregularPins.Residues
import IrregularPins.Partition

/-! A selected block length can depend on the tilted class. Only the resulting aggregate budget is uniform. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins


variable {X Θ F I U B : Type*} [Fintype X] [Fintype Θ]
  [Fintype F] [Fintype I] [Fintype U] [Fintype B]

structure Rows (F I : Type*) [Fintype F] [Fintype I]
    (ρ : Law X) (κ : Law Θ) (Q : Law (X × Θ)) (G : X × Θ → Prop)
    (Yd Yu : X × Θ → U) (Vd : Θ → B) (p s t N R A H L D E : ℝ) where
  width : ℕ
  C : ℝ
  δ : ℝ
  nonneg : 0 ≤ C
  rows : Fin (width+1) → Residue F I ρ κ Q G Yd Yu Vd p s t N (bits (width+1)) C R A H L D
  length : (∑ i, ((rows i).J:ℝ))*bits (width+1) ≤ (↑(width+1:ℕ):ℝ)*N
  errors : (∑ i, (rows i).spent)*bits (width+1) ≤ (↑(width+1:ℕ):ℝ)*(δ*N)
  budget : blockError p N (bits (width+1)) C δ ≤ E

variable {ρ : Law X} {κ : Law Θ} {ν : Law (X × Θ)} {G : X × Θ → Prop}
  {Yd Yu : X × Θ → U} {Vd : Θ → B}
  {p s t N C R A H L D K E : ℝ}

theorem Rows.estimates (r : Rows F I ρ κ ν G Yd Yu Vd p s t N R A H L D E)
    (P : Transfer ν (ρ.pair κ) G K R)
    (hp : 0 ≤ p) (ha : 0 ≤ A) (hL : 0 ≤ L) (hD : 0 ≤ D) :
    PairBounds p s t (weight p) N (rowError E A K H L D) (h ν Yd) (h ν Yu) (v ν Yd Vd) := by
  have he := averaged_hessian r.rows P hp (bits_pos (Nat.succ_pos r.width)) r.nonneg ha hL hD
    (by rw [Fintype.card_fin];exact r.length) (by rw [Fintype.card_fin];exact r.errors)
  have h₁ := he.early
  have h₂ := he.late
  unfold rowError at h₁ h₂
  constructor
  · unfold rowError
    linarith only [h₁,r.budget]
  · unfold rowError
    linarith only [h₂,r.budget]

theorem block_error_small {l δ η : ℝ} (hn : 0 ≤ N) (hl : 0 < l)
    (hd' : δ ≤ 1) (hc : 0 ≤ C)
    (hδ : (p+2)*δ ≤ η/2) (hℓ : 3*C+2*log 2 ≤ (η/2)*l) :
    blockError p N l C δ ≤ η*N := by
  apply mul_le_mul_of_nonneg_right _ hn
  rw [div_le_iff₀ hl,full]
  linarith only [hℓ,mul_le_mul_of_nonneg_right hδ hl.le,mul_le_of_le_one_right hc hd']

end IrregularPins
