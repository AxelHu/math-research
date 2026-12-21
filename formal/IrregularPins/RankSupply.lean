import IrregularPins.RankDraft

/-! From the candidate geometries to the exact Rows interface of the two-branch proof. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins.Persist


variable {X Θ F I U B O V : Type*} [Fintype X] [Fintype Θ]
  [Fintype F] [Fintype I] [Fintype U] [Fintype B] [Fintype O]
  {d H n : ℕ} {b K : ℝ} {T : Tilt (X × Θ) O H}
  {ρ : Law X} {κ : Law Θ} {Yd Yu : X × Θ → U} {Vd : Θ → B}
  {p s t η C₀ : ℝ}

/-- V ranges over planes. Drafts are local chart counts and endpoint
bounds with a specified schedule. They have no averaged error field. -/
structure Geometry (F I V : Type*) [Fintype F] [Fintype I]
    (h : 0 < T.delta) (ρ : Law X) (κ : Law Θ)
    (Yd Yu : X × Θ → U) (Vd : Θ → B) (d n : ℕ) (b K p s t η C₀ : ℝ) where
  J : ℕ
  L : ℕ
  u : ℝ
  δ : ℝ
  within : J ≤ n
  unit : δ ≤ 1
  precision : (p+2)*δ ≤ η/2
  enough : (22+6*(d:ℝ))*u ≤ δ*n
  tubes : Tubes (X × Θ) V d
  schedule : Schedule T tubes J L b K u
  data : ∀ i < L, Nonempty (Draft F I h schedule ρ κ Yd Yu Vd n i p s t η C₀)

theorem Geometry.provide {h : 0 < T.delta}
    (G : Geometry F I V h ρ κ Yd Yu Vd d n b K p s t η C₀)
    (hb : 0 < b) (ht : ∀ x, T.A H x ≤ b) (hc : log (b/T.delta) ≤ K) :
    Nonempty (Rows F I ρ κ (T.law h) T.E Yd Yu Vd p s t (bits n)
      (exp K) (η*bits n) (η*bits n) (η*bits n) C₀ (η*bits n)) := by
  obtain ⟨i,hi,hm⟩ := G.schedule.persistence h hb ht hc
  obtain ⟨D⟩ := G.data i hi
  exact D.supply G.within G.unit G.precision G.enough hm

end IrregularPins.Persist
