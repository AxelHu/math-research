module

public import PhaseRigidity.Ray

@[expose] public section

/-!
# From the graph to local unitaries and a one-copy catalyst

The exact converse here concerns monomial certificates with the stated
componentwise linear action. The conversions in the forward direction
are genuine matrix identities on the full local alphabets.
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

def amplitude (x : ∀ v, X v) : ℂ := ray (q.value x)

def parties := repeatRead (singleRead L)

variable [Fintype I] [Fintype V] [∀ v, Fintype (J v)]

abbrev Certificate (I : Type*) [Fintype I] :=
  Monomial (groupedRead I (parties L)) (groupedWeight I (amplitude q))
    (groupedWeight I (amplitude r))

theorem correction_iff (U : V → Matrix I I (ZMod p)) :
    Factors (columns L I) (residual q r U).value ↔
      ∃ w : Sigma J × Bool → (I → ZMod p) → ℂ, (∀ j t, ‖w j t‖ = 1) ∧
        ∀ z, groupedWeight I (amplitude q) z * ∏ j, w j (groupedRead I (parties L) j z) =
          groupedWeight I (amplitude r) (act X U z) := by
  have h := local_unit_iff (columns L I) (fun z => ∑ i, q.value (z i))
    (fun z => ∑ i, r.value (act X U z i))
  simp only [ray_sum] at h
  exact h

variable [DecidableEq V] [DecidableEq I] [∀ v, Fintype (X v)]

omit [DecidableEq V] in
theorem certificate_iff (hs : Separates L) (U : V → Matrix I I (ZMod p))
    (hu : ∀ v, IsUnit (U v)) :
    (∃ m : Certificate L q r I, ∀ z, m.perm z = act X U z) ↔
    Factors (columns L I) (residual q r U).value := by
  rw [correction_iff L q r U]
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨m.phase,m.norm,fun z => by rw [← hm]; exact m.weight z⟩
  rintro ⟨w,hw,h⟩
  have hj := act_injective L U hs hu
  let σ := Equiv.ofBijective (act X U) ⟨hj,Finite.surjective_of_injective hj⟩
  let e (v : V) := Equiv.ofBijective (U v).mulVec
    ⟨mulVec_injective_of_isUnit (hu v),
      Finite.surjective_of_injective (mulVec_injective_of_isUnit (hu v))⟩
  exact ⟨⟨σ,fun j => e j.1.1,w,hw,fun j z => columns_act L U z j.1,h⟩,fun _ => rfl⟩

def LinearCertificate (I : Type*) [Fintype I] [DecidableEq I] : Prop :=
  ∃ U : V → Matrix I I (ZMod p), (∀ v, IsUnit (U v)) ∧
    ∃ m : Certificate L q r I, ∀ z, m.perm z = act X U z

omit [DecidableEq V] in
theorem linear_iff_compares (hs : Separates L) :
    LinearCertificate L q r I ↔ Compares L q r I := by
  refine exists_congr fun U => and_congr_right fun hu => ?_
  exact certificate_iff L q r hs U hu

theorem linear_iff [Nonempty I] (hs : Separates L) :
    LinearCertificate L q r I ↔ (phaseData L q r).Proportional ∧
      (phaseData L q r).graph.Balanced ∧
      (Even (Fintype.card I) ∨ (phaseData L q r).graph.OddSquare) := by
  rw [linear_iff_compares L q r hs,compares_iff L q r (ZMod.toAddCircle_injective p) hs]

theorem unitary_of_solves (hs : Separates L) (h : (phaseData L q r).Solves I) (c : ℂ) :
    Converts (groupedRead I (parties L))
      (fun z => c * groupedWeight I (amplitude q) z)
      (fun z => c * groupedWeight I (amplitude r) z) := by
  rw [← compares_iff_solves L q r (ZMod.toAddCircle_injective p) hs,
    ← linear_iff_compares L q r hs] at h
  obtain ⟨_,_,m,_⟩ := h
  exact (m.scale c).converts

/-- A monomial two-copy equivalence and an explicit flagged catalyst
for the original pair, with arbitrary common normalization. -/
theorem graph_to_catalyst (hs : Separates L) (hp : (phaseData L q r).Proportional)
    (hb : (phaseData L q r).graph.Balanced) :
    LinearCertificate L q r (Fin 2) ∧
    ∀ c : ℂ, Converts (productRead (parties L) (auxRead (parties L)))
      (fun u => c * productWeight (amplitude q) (auxWeight (amplitude q) (amplitude r)) u)
      (fun u => c * productWeight (amplitude r) (auxWeight (amplitude q) (amplitude r)) u) := by
  have h : LinearCertificate L q r (Fin 2) :=
    (linear_iff_compares L q r hs).mpr
      ((compares_two_iff L q r (ZMod.toAddCircle_injective p) hs).mpr ⟨hp,hb⟩)
  refine ⟨h,?_⟩
  obtain ⟨_,_,m,_⟩ := h
  exact catalytic_conversion m

end PhaseRigidity
