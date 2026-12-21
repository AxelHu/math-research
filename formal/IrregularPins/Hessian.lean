import IrregularPins.Ends

/-! Two entropy inequalities from the raw alphabets and endpoint estimates on one residue class. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins


def rowError (E A K H L C : ℝ) := E + 2*(A+K+H+L) + 3*C

theorem weighted_cost {p s t N E A K H L C X Y Z U V : ℝ}
    (hp : 0 ≤ p) (ha : 0 ≤ A) (hk : 0 ≤ K) (hh : 0 ≤ H) (hc : 0 ≤ C)
    (hx : (s-1)*N-A-K-H-L ≤ X) (hy : t*N-A-K-H-L ≤ Y)
    (hz : U-L-C ≤ Z)
    (hu : X + weight p * Y + (1-weight p) * Z ≤ p*N + E + V + 2*C) :
    (s-1)*N + weight p*(t*N) + (1-weight p)*U ≤ p*N + rowError E A K H L C + V := by
  have hw := weight_pos hp
  have hw' := sub_nonneg.mpr (weight_lt hp).le
  have hlo := mul_nonneg hw' (add_nonneg (add_nonneg ha hk) hh)
  unfold rowError
  linarith only [hx,hu,mul_le_mul_of_nonneg_left hy hw,mul_le_mul_of_nonneg_left hz hw',
    hlo,mul_nonneg hw hc]

variable {X Θ F I U B : Type*} [Fintype X] [Fintype Θ] [Fintype F]
  [Fintype I] [Fintype U] [Fintype B]
  {ρ : Law X} {κ : Law Θ} {ν : Law (X × Θ)} {G : X × Θ → Prop}
  {Y : ℕ → X × Θ → U} {V : ℕ → X × Θ → B} {J : ℕ}
  {f : X × Θ → F} {W : ℕ → X × Θ → I}
  {S T bad : ℕ → X × Θ → Prop}
  {p s t N l C E A K R H L D : ℝ}

theorem row_hessian (P : Transfer ν (ρ.pair κ) G K R)
    (hp : 0 ≤ p) (hl : 0 ≤ l) (hc : 0 ≤ C) (ha : 0 ≤ A) (hL : 0 ≤ L) (hd : 0 ≤ D)
    (ρ₀ : Row ν J p l C Prod.fst W Y V S T bad)
    (ends : Ends ρ κ G J f W Y V s t N R A H L)
    {Yd Yu : X × Θ → U} {Vd : Θ → B}
    (cut : Cutoffs J Prod.fst Y V Yd Yu (pin Vd) D)
    (hcst : rowCost ν J p l C S T bad ≤ p*N+E) :
    PairBounds p s t (weight p) N (rowError E A K H L D)
      (h ν Yd) (h ν Yu) (v ν Yd Vd) := by
  have hx := source_gain P ρ₀.spatial f ends.source hL ends.xroot ends.leaf
  have hy := pin_gain P hL ends.yroot ends.last
  have hh := ends.leaf.nonneg P.pos
  constructor
  · have h₀ := ρ₀.telescope hp hl hc (cut.fits.trans cut.length)
    rw [first_fee _ _ _ _ cut.early,add_zero] at h₀
    have hz := stop_lower ν _ _ _ _ hd hL cut.first_loss ends.yroot
    have hu := (h₀.trans hcst).trans
      (show p*N+E ≤ p*N+E+0+2*D by linarith only [hd])
    simpa only [add_zero] using weighted_cost hp ha P.nonneg hh hd hx hy hz hu
  · have h₀ := ρ₀.telescope hp hl hc cut.length
    have h₁ := ρ₀.last_fee cut.length cut.anchor Yd (pin Vd) hd cut.initial cut.overshoot cut.debt
    have hz := stop_lower ν _ _ _ _ hd hL cut.last_loss ends.yroot
    have hu := h₀.trans (add_le_add hcst h₁)
    rw [← add_assoc] at hu
    exact weighted_cost hp ha P.nonneg hh hd hx hy hz hu

end IrregularPins
