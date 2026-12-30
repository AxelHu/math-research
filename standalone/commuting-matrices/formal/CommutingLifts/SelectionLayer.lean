module
public import CommutingLifts.SelectionPivot

/-!
# Grouping the new columns by their old pivot
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Finset MvPolynomial

variable {n l d e : ℕ}

variable {R : Type*} [CommRing R]

abbrev Layer (n l d : ℕ) :=
  Σ t : ↥(range (d+1)), ↥(compositions n t) × Word n l

namespace Layer

abbrev x (b : Layer n l d) : Powers n := b.2.1.val
abbrev w (b : Layer n l d) : Word n l := b.2.2
def shift (b : Layer n l d) := d - b.1.val
def key (b : Layer n l d) := toLex (b.1.val, level b.x b.w)

theorem wt (b : Layer n l d) : weight b.x = b.1.val := mem_compositions.mp b.2.1.property

theorem bounded (b : Layer n l d) : b.1.val ≤ d :=
  Nat.le_of_lt_succ (mem_range.mp b.1.property)

theorem ext_coords {b b' : Layer n l d} (hx : b.x = b'.x) (hw : b.w = b'.w) : b = b' := by
  have ht : b.1 = b'.1 := Subtype.ext (by rw [← wt b, ← wt b', hx])
  obtain ⟨t,z,v⟩ := b
  obtain ⟨t',z',v'⟩ := b'
  change t = t' at ht
  subst t'
  exact congrArg (Sigma.mk t) (Prod.ext (Subtype.ext hx) hw)

abbrev Mode (b : Layer n l d) (e : ℕ) :=
  Σ k : Fin (zerosAt b.x b.w).card, ↥(finish n e (score b.x b.w + k))

end Layer

abbrev Index (n l d e : ℕ) := Σ b : Layer n l d, b.Mode e

theorem card_index (n l d e : ℕ) :
    Fintype.card (Index n l d e) = Fintype.card (Probe n (l+1) d e) := by
  rw [← card_candidate]
  unfold Index Layer
  erw [Fintype.card_sigma, Fintype.sum_sigma]
  simp only [Candidate, Layer.Mode, Fintype.card_sigma, Fintype.card_coe,
    Fintype.sum_prod_type, Layer.x, Layer.w]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro w _
  rw [Fin.sum_univ_eq_sum_range (fun k => (finish n e (score x.val w+k)).card)]
  exact (sum_coe_sort _ (fun k => (finish n e (score x.val w+k)).card)).symm

def candidateTable (B : System n l R) (p : Index n l d e) : Table n (l+1) R :=
  extendTable (B p.1.x p.1.w) p.1.shift p.2.1.val p.2.2.val

theorem candidate_realized {B : System n l R} (hb : Triangular B) (p : Index n l d e) :
    Realized (candidateTable B p) :=
  (hb p.1.x p.1.w).realized.extend ..

theorem candidate_graded {B : System n l R} (hb : Triangular B) (p : Index n l d e) :
    Graded d e (candidateTable B p) := by
  have hh := (hb p.1.x p.1.w).graded.extend p.1.shift p.2.1.val p.2.2.val
  have hx : weight p.1.x + p.1.shift = d := by
    rw [Layer.wt, Layer.shift, Nat.add_sub_of_le p.1.bounded]
  rw [hx, mem_finish.mp p.2.2.property] at hh
  exact hh

theorem candidate_change {S : Type*} [CommRing S] (f : R →+* S)
    (B : System n l R) (p : Index n l d e) :
    changeRing f (candidateTable B p) = candidateTable (mapSystem f B) p := by
  funext y v
  simp [changeRing, candidateTable, extendTable, mapSystem, apply_ite (MvPolynomial.map _)]

end Plane

end
end CommutingLifts
