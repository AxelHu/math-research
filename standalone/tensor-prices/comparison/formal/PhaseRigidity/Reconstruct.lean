module

public import PhaseRigidity.Slices

@[expose] public section

/-!
# Reconstruction from pair slices

The finite decomposition uses only values on the individual slots and
the mixed differences between them. It is valid in all characteristics.
-/

noncomputable section

namespace PhaseRigidity

variable {A : Type*} [AddCommGroup A]
variable {p : ℕ} [Fact p.Prime] {ι : ZMod p →+ A}

theorem reconstruct {K Y Z H S : Type*} [Fintype K] [AddCommGroup Z] [Module (ZMod p) Z]
    (R : K → Y → H) (q : Phase ι Z) (u : S → Y → Z)
    (hu : ∀ a, Factors R (fun z => q.value (u a z)))
    (hp : ∀ a b, Factors R (fun z => polar q.value (u a z) (u b z))) (s : Finset S) :
    Factors R (fun z => q.value (∑ a ∈ s, u a z)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,q.origin]
    exact Factors.zero
  | @insert a s ha ih =>
    have h := Factors.sum s (fun b z => polar q.value (u a z) (u b z)) (fun b _ => hp a b)
    refine (h.add (hu a) |>.add ih).congr fun z => ?_
    rw [Finset.sum_insert ha]
    have he : ∑ b ∈ s, polar q.value (u a z) (u b z) =
        polar q.value (u a z) (∑ b ∈ s, u b z) := by simp only [Phase.eval,map_sum]
    rw [he]
    unfold polar
    abel

variable {V I : Type*} {J X : V → Type*}
variable [∀ v, AddCommGroup (X v)] [∀ v, Module (ZMod p) (X v)]
variable {L : ∀ v, J v → X v →ₗ[ZMod p] ZMod p}
variable {q : Phase ι (I → ∀ v, X v)}
variable [DecidableEq V] [DecidableEq I] [∀ v, Fintype (J v)]

theorem Slices.diagonal [IsDivisibleBy A ℕ] (h : Slices L q)
    (hi : Function.Injective ι) (hs : Separates L) (v : V) (i : I) :
    Factors (readout (L v)) (fun x => q.value (slot X v i x)) := by
  let r := q.pull (slotLinear (p := p) X v i)
  apply (r.law.factors_iff hi (L v) (hs v)).mpr
  refine (h.internal v i i).congr fun ⟨x,y⟩ => ?_
  change _ = polar (fun u => q.value (slotLinear (p := p) X v i u)) x y
  simp only [polar,map_add,slotLinear_apply]

variable [Fintype V]

theorem Slices.pair (h : Slices L q) (a b : I × V) :
    Factors (columns L I) (fun z =>
      polar q.value (slot X a.2 a.1 (z a.1 a.2)) (slot X b.2 b.1 (z b.1 b.2))) := by
  obtain ⟨i,v⟩ := a
  obtain ⟨j,w⟩ := b
  by_cases he : v = w
  · subst w
    exact lift_pair L v i j (h.internal v i j)
  exact Factors.zero.congr fun z => (h.cross v w he i j _ _).symm

theorem Slices.factors [IsDivisibleBy A ℕ] [Fintype I] (h : Slices L q)
    (hi : Function.Injective ι) (hs : Separates L) :
    Factors (columns L I) q.value := by
  have ht := reconstruct (columns L I) q
    (fun (a : I × V) z => slot X a.2 a.1 (z a.1 a.2))
    (fun a => lift_component L a.2 a.1 (h.diagonal hi hs a.2 a.1))
    h.pair Finset.univ
  exact ht.congr fun z => congrArg q.value (slot_sum z)

theorem factors_iff_slices [IsDivisibleBy A ℕ] [Fintype I]
    (hi : Function.Injective ι) (hs : Separates L) :
    Factors (columns L I) q.value ↔ Slices L q :=
  ⟨slices_of_factors L q,fun h => h.factors hi hs⟩

end PhaseRigidity
