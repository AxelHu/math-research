import SemigroupLimits.Pattern

/-!
# A weighted bound for relations with an incidence cover

Each relation tuple needs at least one witness. Multipliers do not
contribute a cardinality factor, even if the alphabet is very large.
-/

namespace SemigroupLimits

noncomputable section

open Finset
open scoped Classical

variable {n : ℕ} {I A B T : Type*}

def Covers (P : T → Pattern n I A B) (R : (I → B) → Prop) : Prop :=
  ∀ v, R v → ∃ t x, ∀ i, (P t).read i x = some (v i)

variable [Fintype I] [Fintype A] [Fintype B] [Fintype T]

theorem Covers.weighted [DecidableEq I] {P : T → Pattern n I A B} {R : (I → B) → Prop}
    (h : Covers P R) (d : A) (w : I → B → ℝ) (hw : ∀ i b, 0 ≤ w i b) :
    ∑ v, (if R v then ∏ i, w i (v i) else 0)
    ≤ Fintype.card T * ∏ i, √(∑ b, w i b ^ 2) := by
  let W (v : I → B) := if R v then ∏ i, w i (v i) else 0
  let G (u : T × (Fin n → A)) := ∏ i, (P u.1).row (w i) i u.2
  let V (v : I → B) (u : T × (Fin n → A)) := ∀ i, (P u.1).read i u.2 = some (v i)
  have hsum : ∑ v, W v ≤ ∑ u, G u := by
    apply sum_by_match W G V
    · exact fun u => prod_nonneg fun i _ => (P u.1).row_nonneg (hw i) i u.2
    · intro v v' u hv hv'
      funext i
      exact Option.some.inj ((hv i).symm.trans (hv' i))
    · intro v hv
      by_cases hR : R v
      · obtain ⟨t, x, hx⟩ := h v hR
        refine ⟨(t, x), hx, ?_⟩
        rw [show W v = _ from if_pos hR]
        apply le_of_eq
        apply prod_congr rfl
        intro i _
        simp [Pattern.row, hx]
      · rw [show W v = _ from if_neg hR] at hv
        exact (lt_irrefl _ hv).elim
  apply hsum.trans
  rw [Fintype.sum_prod_type]
  have ht := sum_le_sum (s := univ) (fun t _ => (P t).bound d w hw)
  simpa [G] using ht

/-- A relation appropriate to an absolute fourth moment. -/
def quartet (k : B → ℤ) (v : Fin 4 → B) : Prop :=
  k (v 0) + k (v 1) = k (v 2) + k (v 3)

theorem Covers.quartic {P : T → Pattern n (Fin 4) A B} {k : B → ℤ}
    (h : Covers P (quartet k)) (d : A) (w : B → ℝ) (hw : ∀ b, 0 ≤ w b) :
    ∑ v, (if quartet k v then ∏ i, w (v i) else 0) ≤
      Fintype.card T * (∑ b, w b ^ 2)^2 := by
  apply (h.weighted d (fun _ => w) (fun _ => hw)).trans
  rw [prod_const, card_univ, Fintype.card_fin, show 4 = 2*2 from rfl, pow_mul,
    Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))]

end
end SemigroupLimits
