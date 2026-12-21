import IrregularPins.Codes

/-! A single charge for an entire chain of radial revelations, with an approximate stopping depth. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins


variable {Ω F I J A B : Type*} [Fintype Ω] (Q : Law Ω)

def history (f : Ω → F) (Y : Ω → I) (V : Ω → J) := bundle (bundle f Y) V

def radial (f : Ω → F) (Y : Ω → I) (V : Ω → J) (Z : Ω → A) (W : Ω → B) :=
  givenH Q (bundle (history f Y V) Z) W

theorem determined {f : Ω → F} {Y : Ω → I} (h : Refines Y f) : givenH Q f Y = 0 := by
  unfold givenH increase
  rw [entropy_eq Q (pair_ref (self_ref f) h) (first_ref f Y),sub_self]

theorem split_step {f : Ω → F} {Y : Ω → I} {V : Ω → J} {Z : Ω → A} {W : Ω → B}
    (hy : Refines Y Z) (hv : Refines V W) :
    increase Q (history f Y V) (history f Z W) =
      givenH Q (history f Y V) Z + radial Q f Y V Z W := by
  have hf : Refines (history f Y V) (history f Z W) :=
    bundle_ref (bundle_ref (self_ref _) hy) hv
  have he : Refines (bundle Z W) (history f Z W) :=
    pair_ref ((second_ref _ _).trans (first_ref _ _)) (second_ref _ _)
  have hg : Refines (history f Z W) (bundle (history f Y V) (bundle Z W)) := by
    refine pair_ref (pair_ref ?_ ?_) ?_
    · exact ((first_ref _ _).trans (first_ref _ _)).trans (first_ref _ _)
    · exact (first_ref _ _).trans (second_ref _ _)
    · exact (second_ref _ _).trans (second_ref _ _)
  unfold radial
  rw [← givenH_chain,givenH,increase,increase,entropy_eq Q hg (pair_ref hf he)]

/-- On each nontrivial refinement it suffices that the newly decoded
direction Z determines a single coarse reference direction A₀. -/
theorem radial_step [Fintype F] [Fintype I] [Fintype A] [Fintype J]
    {f : Ω → F} {Y Z : Ω → I} {V W : Ω → J} (A₀ : Ω → A)
    (hv : Refines V W) (h : Refines W V ∨ Refines A₀ Z) :
    radial Q f Y V Z W ≤ givenH Q (bundle f A₀) W - givenH Q (bundle f A₀) V := by
  rw [givenH_add Q (bundle f A₀) hv,add_sub_cancel_left]
  rcases h with hm|hm
  · have he : Refines W (bundle (history f Y V) Z) :=
      hm.trans ((second_ref _ _).trans (first_ref _ _))
    rw [radial,determined Q he]
    exact givenH_ge Q _ _
  · apply conditioning Q
    exact pair_ref (pair_ref
      (((first_ref _ _).trans (first_ref _ _)).trans (first_ref _ _))
      (hm.trans (second_ref _ _))) ((second_ref _ _).trans (first_ref _ _))

variable [Fintype F] [Fintype I] [Fintype J] [Fintype A]

theorem radial_sum (f : Ω → F) (Y : ℕ → Ω → I) (V : ℕ → Ω → J) (A₀ : Ω → A)
    {u : ℕ} (hv : ∀ i < u, Refines (V i) (V (i+1)))
    (h : ∀ i < u, Refines (V (i+1)) (V i) ∨ Refines A₀ (Y (i+1))) :
    (∑ i ∈ range u, radial Q f (Y i) (V i) (Y (i+1)) (V (i+1))) ≤
      givenH Q (bundle f A₀) (V u) := by
  apply le_trans (sum_le_sum (fun i hi =>
    radial_step (f:=f) (Y:=Y i) Q A₀ (hv i (mem_range.mp hi)) (h i (mem_range.mp hi))))
  rw [sum_range_sub (fun i => givenH Q (bundle f A₀) (V i))]
  exact sub_le_self _ (givenH_ge _ _ _)

/-- Paying for the fixed reference direction up to D, and for a possible
overshoot of the pin cell, only once per residue class. -/
theorem adjust_stop {K : Type*} [Fintype K] (f : Ω → F) (A₀ : Ω → A)
    (Y : Ω → I) (V : Ω → J) (W : Ω → K) :
    givenH Q (bundle f A₀) W ≤
      givenH Q (bundle f Y) V + givenH Q (bundle f A₀) Y + givenH Q V W := by
  have h₁ := givenH_mono Q (bundle f A₀) (second_ref Y (bundle V W))
  have h₂ := givenH_mono Q (bundle f A₀) (second_ref V W)
  have h₃ : Refines (bundle f Y) (bundle (bundle f A₀) Y) :=
    bundle_ref (first_ref _ _) (self_ref _)
  rw [givenH_chain Q (bundle f A₀) Y] at h₁
  rw [givenH_chain Q (bundle (bundle f A₀) Y)] at h₁
  linarith only [h₁,h₂,conditioning Q h₃ V,
    conditioning Q (second_ref (bundle (bundle f A₀) Y) V) W]

end IrregularPins
