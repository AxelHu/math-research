module
public import CommutingLifts.SelectionSeparate
public import CommutingLifts.SelectionVandermonde

/-!
# Independence over every field and every integral domain
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Finset MvPolynomial

variable {n l d e : ℕ}

variable {R : Type*} [CommRing R]

open Fin.Embedding

/-- Linear independence on the actual restrictions, before reading off
the distinguished coefficients. -/
theorem candidates_independent [IsDomain R] {B : System n l R} (hb : Triangular B)
    (c : Index n l d e → R)
    (h : ∀ y v, (∑ p, c p • candidateTable B p y v) = 0) : c = 0 := by
  classical
  let s := univ.filter fun p => c p ≠ 0
  by_contra hc
  have hs : s.Nonempty := by
    by_contra he
    apply hc
    funext p
    by_contra hne
    exact he ⟨p, mem_filter.mpr ⟨mem_univ _, hne⟩⟩
  obtain ⟨⟨b, r⟩, hr, hmax⟩ := exists_max_image s (fun p => p.1.key) hs
  let g := fun u : b.Mode e => c ⟨b,u⟩
  have hg : g = 0 := by
    apply recover_layer b g (B b.x b.w b.x b.w) (hb b.x b.w).ne_zero
    intro i hi
    let y := raiseAt b.x i b.shift
    let v := snoc b.w (mem_free.mp (mem_filter.mp hi).1)
    have hz := h y v
    rw [Fintype.sum_sigma] at hz
    rw [sum_eq_single b] at hz
    · simpa only [g, y, v, own_layer B b _ i hi] using hz
    · intro a _ hne
      apply sum_eq_zero
      intro u _
      by_cases hu : c ⟨a,u⟩ = 0
      · rw [hu, zero_smul]
      · have hle : a.key ≤ b.key := hmax ⟨a,u⟩ (mem_filter.mpr ⟨mem_univ _,hu⟩)
        rw [other_layer hb b a hle hne u i hi, smul_zero]
    · simp
  exact (mem_filter.mp hr).2 (congrFun hg r)

def combination (B : System n l R) (c : Index n l d e → R) : Table n (l+1) R :=
  ∑ p, c p • candidateTable B p

theorem combination_apply (B : System n l R) (c : Index n l d e → R)
    (y : Powers n) (v : Word n (l+1)) :
    combination B c y v = ∑ p, c p • candidateTable B p y v := by
  unfold combination Table
  simp only [Finset.sum_apply, Pi.smul_apply]

theorem probe_combination (B : System n l R) (c : Index n l d e → R)
    (q : Probe n (l+1) d e) :
    probe (combination B c) q = ∑ p, c p * probe (candidateTable B p) q := by
  simp only [probe, combination_apply, coeff_sum, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]

theorem combination_realized {B : System n l R} (hb : Triangular B) (c : Index n l d e → R) :
    Realized (combination B c) :=
  Realized.sum _ _ (fun p _ => (candidate_realized hb p).smul (c p))

theorem combination_graded {B : System n l R} (hb : Triangular B) (c : Index n l d e → R) :
    Graded d e (combination B c) := by
  constructor
  · intro y v hy
    rw [combination_apply]
    exact sum_eq_zero fun p _ => by
      rw [(candidate_graded hb p).vanish y v hy, smul_zero]
  · intro y v
    rw [combination_apply]
    apply IsHomogeneous.sum
    intro p _
    rw [MvPolynomial.smul_eq_C_mul]
    simpa only [zero_add] using
      (isHomogeneous_C (Fin n) (c p)).mul ((candidate_graded hb p).homogeneous y v)

theorem candidate_columns [IsDomain R] {B : System n l R} (hb : Triangular B)
    (c : Index n l d e → R)
    (h : ∀ q : Probe n (l+1) d e, ∑ p, c p * probe (candidateTable B p) q = 0) :
    c = 0 := by
  have ht := probes_injective (combination_graded hb c)
    ((combination_realized hb c).compatible d) (fun q => (probe_combination B c q).trans (h q))
  apply candidates_independent hb
  intro y v
  rw [← combination_apply, ht]
  rfl

end Plane

end
end CommutingLifts
