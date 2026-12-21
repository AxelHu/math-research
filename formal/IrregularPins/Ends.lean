import IrregularPins.Cutoffs

/-! Recover the spatial and the pin totals from original-law endpoint estimates. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins


variable {Ω I F : Type*} [Fintype Ω] [Fintype I] [Fintype F]
  {P Q : Law Ω} {G : Ω → Prop} {K R A H L : ℝ}

def original (P : Law Ω) (f : Ω → F) (g : Ω → I) (x : Ω) :=
  (P.fibre f (f x)).massAt g x

theorem source_gain {J : ℕ} (D : Transfer Q P G K R) {X : ℕ → Ω → I}
    (hs : ∀ i < J, Refines (X (i+1)) (X i)) (f : Ω → F)
    (hf : Refines f (X J)) (hl : 0 ≤ L) (hb : branching f (X J) L)
    (ht : Tail P G R H A (original P f (X 0))) :
    A-K-H-L ≤ increase Q (X J) (X 0) := by
  have hh := D.read f (X 0) ht (fun _ _ _ => le_rfl)
  have hg := givenH_cap Q hl hb
  have he (j) (hj : j ≤ J) : Refines (X j) (X 0) := by
    induction j with
    | zero => exact self_ref _
    | succ j ih => exact (hs j hj).trans (ih (Nat.le_of_succ_le hj))
  rw [givenH_eq Q (hf.trans (he J le_rfl))] at hh
  rw [givenH_eq Q hf] at hg
  unfold increase at *
  linarith only [hh,hg]

variable {X Θ B : Type*} [Fintype X] [Fintype Θ] [Fintype B]
  {ρ : Law X} {κ : Law Θ} {ν : Law (X × Θ)} {E : X × Θ → Prop}
  {Y : ℕ → X × Θ → I} {V : ℕ → X × Θ → B} {J : ℕ}

theorem pin_gain (D : Transfer ν (ρ.pair κ) E K R) (hl : 0 ≤ L)
    (hb : branching Prod.fst (joint Prod.fst Y V 0) L)
    (ht : Tail (ρ.pair κ) E R H A (unscaled κ (V J))) :
    A-K-H-L ≤ increase ν (joint Prod.fst Y V 0) (joint Prod.fst Y V J) := by
  have ht' := basic D ht
  unfold h at ht'
  have he : Refines (V J) (joint Prod.fst Y V J) := second_ref _ _
  have hh := ht'.trans (givenH_mono ν Prod.fst he)
  have hg := givenH_cap ν hl hb
  rw [givenH_eq ν (joint_base _ _ _ _)] at hh hg
  unfold increase at *
  linarith only [hh,hg]

/-- F is the spatial prior and the first product coordinate contains
the source and noise. Neither terminal entropy is assumed. -/
structure Ends (ρ : Law X) (κ : Law Θ) (E : X × Θ → Prop)
    (J : ℕ) (f : X × Θ → F) (W : ℕ → X × Θ → I)
    {U : Type*} [Fintype U] (Y : ℕ → X × Θ → U) (V : ℕ → X × Θ → B)
    (s t N R A H L : ℝ) : Prop where
  source : Refines f (W J)
  xroot : branching f (W J) L
  yroot : branching Prod.fst (joint Prod.fst Y V 0) L
  leaf : Tail (ρ.pair κ) E R H ((s-1)*N-A) (original (ρ.pair κ) f (W 0))
  last : Tail (ρ.pair κ) E R H (t*N-A) (unscaled κ (V J))

end IrregularPins
