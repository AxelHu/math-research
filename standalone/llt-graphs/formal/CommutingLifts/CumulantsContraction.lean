module
public import CommutingLifts.CumulantsDiagram
public import CommutingLifts.CumulantsVariables

/-!
# Exactness of a relative complex with a cut certificate
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants
namespace Chains.Diagram

variable {P : Type*} [PartialOrder P] [OrderTop P] {n : ℕ}
  {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (D : Diagram P R M)

/-- The scalar r clears every inverse to the restriction a ↦ m a.
The definition uses only the ambient module, without fractions. -/
def Clears (m : P → P) (r : R) : Prop :=
  ∀ a v, v ∈ LinearMap.range (D.emb (m a)) → r • v ∈ LinearMap.range (D.emb a)

variable {m : P → P} {r : R}

theorem lifted_prism (h : D.Clears m r) (htop : ∀ a, m a ≠ ⊤) (v : D.Vec (n+1)) :
    ∃ w : D.Vec n, ∀ l : List P, l.length = n → l.Pairwise (· < ·) →
      D.read w l = r • prism m (D.read v) l := by
  have hmem : ∀ l, Good n l →
      r • prism m (D.read v) l ∈ LinearMap.range (D.emb (l.headD ⊤)) := by
    intro l hl
    apply h
    apply prism_mem
    intro t ht
    cases l with
    | nil => exact (hl.nonempty rfl).elim
    | cons a l =>
      obtain ⟨u, rfl⟩ := ht.head
      exact D.range v (m a :: u)
  obtain ⟨w, hw⟩ := D.pack n _ hmem
  refine ⟨w, ?_⟩
  intro l hlen hs
  by_cases he : ⊤ ∈ l
  · exact hw _ ⟨hlen,hs,he⟩
  have hn : ¬ Good n l := fun hg => he hg.2.2
  rw [read, dite_eq_right hn]
  have hp : prism m (D.read v) l = 0 := by
    apply prism_vanish
    intro t ht
    by_contra hz
    rcases ht.belongs _ (D.support _ _ hz).2.2 with h₁ | ⟨a, _, ha⟩
    · exact he h₁
    · exact htop a ha
  rw [hp, smul_zero]

/-- The lift, followed by the differential, recovers r times the cocycle.
Only weak chains occur in the homotopy calculation. -/
theorem contracted (hm : Monotone m) (hs : ∀ a, m a ≤ a)
    (htop : ∀ a, m a ≠ ⊤) (h : D.Clears m r) :
    D.complex.Killed r := by
  intro i v hv
  change D.boundary (i+1) v = 0 at hv
  obtain ⟨w, hw⟩ := D.lifted_prism h htop v
  refine ⟨w, ?_⟩
  apply D.ext
  intro l hl
  have h₁ : D.read v (l.map m) = 0 := by
    by_contra hn
    obtain ⟨a, _, ha⟩ := List.mem_map.mp (D.support _ _ hn).2.2
    exact htop a ha
  have h₂ : prism m (delta (D.read v)) l = 0 := by
    apply prism_vanish
    intro t ht
    rw [← D.boundary_weak _ _ (ht.ordered hm hs hl.weak), hv, D.read_zero]
  have hid := prism_identity m (D.read v) l
  rw [h₁, h₂, add_zero, sub_zero] at hid
  change D.read (r • v) l = D.read (D.boundary i w) l
  rw [D.read_smul, D.boundary_good w l hl, ← hid, ← delta_smul]
  apply delta_eq
  intro t ht
  have hh := ht.shorter
  rw [hl.1] at hh
  exact (hw t (Nat.succ.inj hh) (hl.2.1.sublist ht.sub)).symm

end Chains.Diagram


namespace Chains.Diagram

open Coordinate

variable {P : Type*} [SemilatticeInf P] [OrderTop P]
  {K M : Type*} [CommRing K] {s : ℕ} [AddCommGroup M] [Module (Pol K s) M]
  (D : Diagram P (Pol K s) M)

/-- A certificate for a two-sided cut.  Each factor of the denominator
joins colors separated by that cut. -/
def AcrossCuts : Prop :=
  ∀ S : Set (Option (Fin s)), none ∈ S → (∃ j, j ∉ S) →
    ∃ η : P, η ≠ ⊤ ∧ ∃ L : List (Option (Fin s) × Option (Fin s)),
      (∀ e ∈ L, e.1 ∈ S ∧ e.2 ∉ S) ∧
      D.Clears (fun a => a ⊓ η) (L.map fun e => color e.1 - color e.2).prod

theorem support_of_meet (h : D.AcrossCuts) : D.complex.CutSupport color none := by
  intro S hz hd
  obtain ⟨η, hη, L, hL, hc⟩ := h S hz hd
  refine ⟨L, hL, D.contracted (fun _ _ hab => inf_le_inf_right _ hab)
    (fun _ => inf_le_left) ?_ hc⟩
  intro a he
  apply hη
  exact top_le_iff.mp (he ▸ (show a ⊓ η ≤ η from inf_le_right))

/-- Integral or field coefficients, including characteristic two. -/
theorem exact_below (h : D.AcrossCuts)
    (i : ℕ) (hi : i < s) (v : D.Vec (i+1)) (hv : D.boundary (i+1) v = 0) :
    ∃ u, v = D.boundary i u :=
  Coordinate.exact (D := D.slot) D.complex (D.support_of_meet h) i hi v hv

end Chains.Diagram

end Cumulants

end
end CommutingLifts
