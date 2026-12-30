module

public import PhaseRigidity.Rigidity
public import PhaseRigidity.Monomial
public import PhaseRigidity.Unitary

@[expose] public section

/-!
# Classification for arbitrary local unitaries on the aligned support

The local matrices in `Equivalent` can mix the copy coordinates and
are not required to be monomial. The proof extracts a monomial
certificate, centers its permutations, and recovers component matrices
from circuit and mixed-difference tests.
-/

noncomputable section

namespace PhaseRigidity

open Matrix

variable {p : ℕ} [Fact p.Prime]
variable {V I : Type*} {J X : V → Type*}
variable [∀ v, AddCommGroup (X v)] [∀ v, Module (ZMod p) (X v)]
variable (L : ∀ v, J v → X v →ₗ[ZMod p] ZMod p)


open PhaseDetection.Tensor

variable (q r : CirclePhase p (∀ v, X v))
variable [Fintype V] [∀ v, Fintype (J v)] [Fintype I]

theorem certificate_local (m : Certificate L q r I) :
    Factors (columns L I) (fun z =>
      (q.copies I).value z - (r.copies I).value (m.perm z)) := by
  apply (local_unit_iff (columns L I) (q.copies I).value
    (fun z => (r.copies I).value (m.perm z))).mpr
  refine ⟨m.phase,m.norm,fun z => ?_⟩
  simp only [Phase.copies,ray_sum]
  exact m.weight z

theorem certificate_center (m : Certificate L q r I) :
    ∃ T e, Compatible L q r (I := I) T e := by
  let T := fun z => m.perm z - m.perm 0
  let e := fun j : Sigma J => fun t => m.localPerm (j,true) t - m.localPerm (j,true) 0
  have he (j : Sigma J) (z : I → ∀ v, X v) :
      columns L I j (m.perm z) = m.localPerm (j,true) (columns L I j z) :=
    m.read (j,true) z
  have ht : Centered L T e := by
    refine ⟨sub_self _,fun _ => sub_self _,fun j _ _ h =>
      (m.localPerm (j,true)).injective (sub_left_inj.mp h),fun j z => ?_⟩
    have hh : columns L I j (T z) = columns L I j (m.perm z) -
        columns L I j (m.perm 0) := by
      ext i
      simp [columns,singleRead,T]
    rw [hh,he,he,columns_zero]
  refine ⟨T,e,compatible_of_local ht (m.perm 0) ?_⟩
  simpa only [T,sub_add_cancel] using certificate_local L q r m

variable [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq I]

/-- Local-unitary conversion by arbitrary square matrices with
orthonormal columns on the doubled grouped alphabet. -/
def Equivalent (I : Type*) [Fintype I] [DecidableEq I] : Prop :=
  Converts (groupedRead I (parties L)) (groupedWeight I (amplitude q))
    (groupedWeight I (amplitude r))

theorem equivalent_iff_certificate (hs : Separates L) :
    Equivalent L q r I ↔ Nonempty (Certificate L q r I) := by
  have hn (f : CirclePhase p (∀ v, X v)) (z : I → ∀ v, X v) :
      ‖groupedWeight I (amplitude f) z‖ = 1 := by
    simp [groupedWeight,amplitude,norm_prod,ray_norm]
  exact doubled_iff (R := columns L I) (columns_injective L hs) (hn q) (hn r)

theorem equivalent_iff_compares (hc : Configuration L) :
    Equivalent L q r I ↔ Compares L q r I := by
  rw [equivalent_iff_certificate L q r hc.sep]
  constructor
  · rintro ⟨m⟩
    obtain ⟨_,_,h⟩ := certificate_center L q r m
    exact h.compares (ZMod.toAddCircle_injective p) hc
  intro h
  obtain ⟨_,_,m,_⟩ := (linear_iff_compares L q r hc.sep).mpr h
  exact ⟨m⟩

theorem equivalent_iff_solves (hc : Configuration L) :
    Equivalent L q r I ↔ (phaseData L q r).Solves I := by
  rw [equivalent_iff_compares L q r hc,
    compares_iff_solves L q r (ZMod.toAddCircle_injective p) hc.sep]

theorem equivalent_iff [Nonempty I] (hc : Configuration L) :
    Equivalent L q r I ↔ (phaseData L q r).Proportional ∧
      (phaseData L q r).graph.Balanced ∧
      (Even (Fintype.card I) ∨ (phaseData L q r).graph.OddSquare) := by
  rw [equivalent_iff_solves L q r hc,Blocks.solves_iff]

theorem equivalent_two_iff (hc : Configuration L) :
    Equivalent L q r (Fin 2) ↔
      (phaseData L q r).Proportional ∧ (phaseData L q r).graph.Balanced := by
  rw [equivalent_iff_solves L q r hc,Blocks.solves_two_iff]

theorem equivalent_trichotomy (hc : Configuration L) :
    (∀ k : ℕ, 0 < k → ¬ Equivalent L q r (Fin k)) ∨
    (∀ k : ℕ, 0 < k → (Equivalent L q r (Fin k) ↔ Even k)) ∨
    (∀ k : ℕ, 0 < k → Equivalent L q r (Fin k)) := by
  have he (k : ℕ) (hk : 0 < k) :
      Equivalent L q r (Fin k) ↔ (phaseData L q r).Proportional ∧
        (phaseData L q r).graph.Solves (Fin k) := by
    let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
    rw [equivalent_iff_solves L q r hc,Blocks.solves_iff_graph]
  by_cases hp : (phaseData L q r).Proportional
  · rcases (phaseData L q r).graph.trichotomy with h | h | h
    · exact Or.inl fun k hk hu => h k hk ((he k hk).mp hu).2
    · exact Or.inr (Or.inl fun k hk => by rw [he k hk,and_iff_right hp,h k hk])
    exact Or.inr (Or.inr fun k hk => (he k hk).mpr ⟨hp,h k hk⟩)
  exact Or.inl fun k hk h => hp ((he k hk).mp h).1

theorem catalytic_of_equivalent [Nonempty I] (hc : Configuration L)
    (h : Equivalent L q r I) (c : ℂ) :
    Converts (productRead (parties L) (auxRead (parties L)))
      (fun u => c * productWeight (amplitude q) (auxWeight (amplitude q) (amplitude r)) u)
      (fun u => c * productWeight (amplitude r) (auxWeight (amplitude q) (amplitude r)) u) := by
  obtain ⟨hp,hb,_⟩ := (equivalent_iff L q r hc).mp h
  exact (graph_to_catalyst L q r hc.sep hp hb).2 c

end PhaseRigidity
