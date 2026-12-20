import PriorityCosts.Orders
import PriorityCosts.Bounds

/-!
Nine labels. If a transfer t is made from I to a different triple A,
the tail equation at I is gap * Pr(tail = I) = t - eta. This rules out
concentration and identifies the smallest admissible transfer for this
one equation. Compatibility of all other tails is a separate question.
-/
noncomputable section
namespace PriorityCosts
open Finset Real

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
variable {I A J : Finset ι}

/-- The exact right-hand side of the center dual equations. -/
def target (I A J : Finset ι) (t : ℝ) (S : Finset ι) :=
  √(S.card : ℝ) + atom I (m3-t) S + atom A t S + atom J m6 S

theorem triple_root (hn : Fintype.card ι = 9) (hi : I.card = 3) :
    alt I (fun S => √(S.card : ℝ)) = alternatingRoot := by
  rw [alt_size I (fun k => √(k : ℝ)),card_compl,hn,hi]
  norm_num [sum_range_succ,Nat.choose,alternatingRoot,four,nine_root]
  ring

theorem target_defect (hn : Fintype.card ι = 9)
    (hi : I.card = 3) (ha : A.card = 3) (hj : J.card = 6)
    (hne : I ≠ A) (hsub : I ⊆ J) (t : ℝ) :
    alt I (target I A J t) = eta - t := by
  have hna : ¬ I ⊆ A := fun h =>
    hne (eq_of_subset_of_card_le h (by rw [hi,ha]))
  unfold target
  rw [alt_add,alt_add,alt_add,triple_root hn hi,alt_atom,alt_atom,alt_atom,
    if_pos Subset.rfl, if_neg hna, if_pos hsub,hi,hj]
  norm_num
  linarith only [defect]

variable [Fintype Ω]

/-- At the center B_j is the gradient coefficient at first contact.
The equations only need to be imposed on nonempty sets. -/
def dual (σ : Ω → (Fin 9 ≃ ι)) (p : Ω → ℝ) (I A J : Finset ι) (t : ℝ) :=
  ∀ S : Finset ι, S.Nonempty →
    ∑ ω, p ω * nine (first (σ ω) S) = target I A J t S

theorem forced {σ : Ω → (Fin 9 ≃ ι)} {p : Ω → ℝ} {t : ℝ}
    (hi : I.card = 3) (ha : A.card = 3) (hj : J.card = 6)
    (hne : I ≠ A) (hsub : I ⊆ J) (hd : dual σ p I A J t)
    (hn : Fintype.card ι = 9) :
    gap * probability p (fun ω => tail (σ ω)) I = t - eta := by
  have hi' : I.Nonempty := card_pos.mp (by rw [hi]; decide)
  have hc : Iᶜ.Nonempty := card_pos.mp (by rw [card_compl, hn,hi]; decide)
  let T := fun ω => tail (σ ω)
  have he : alt I (mean p 9 (nine 8) (drop nine) T) = alt I (target I A J t) := by
    apply sum_congr rfl
    intro B _
    have hb : (I ∪ B).Nonempty := hi'.mono subset_union_left
    have hm : mean p 9 (nine 8) (drop nine) T (I ∪ B) = target I A J t (I ∪ B) := by
      refine Eq.trans ?_ (hd _ hb)
      apply sum_congr rfl
      intro ω _
      rw [show T ω = tail (σ ω) from rfl, score_first]
    rw [hm]
  rw [extract I (by rw [hi]; decide) hc _ _ _ T
    (fun ω _ h => tail_card (σ ω) h.le),target_defect hn hi ha hj hne hsub] at he
  rw [hi] at he
  have eg : drop nine 3 = gap := rfl
  rw [eg] at he
  change gap * probability p T I = _
  linarith only [he]

theorem transfer_lower {σ : Ω → (Fin 9 ≃ ι)} {p : Ω → ℝ} {t : ℝ}
    (hi : I.card = 3) (ha : A.card = 3) (hj : J.card = 6)
    (hne : I ≠ A) (hsub : I ⊆ J) (hd : dual σ p I A J t)
    (hn : Fintype.card ι = 9) (hp : ∀ ω, 0 ≤ p ω) : eta ≤ t := by
  have h := mul_nonneg gap_pos.le (probability_nonneg p (fun ω => tail (σ ω)) I hp)
  rw [forced hi ha hj hne hsub hd hn] at h
  exact sub_nonneg.mp h

theorem no_concentration {σ : Ω → (Fin 9 ≃ ι)} {p : Ω → ℝ}
    (hi : I.card = 3) (ha : A.card = 3) (hj : J.card = 6)
    (hne : I ≠ A) (hsub : I ⊆ J)
    (hn : Fintype.card ι = 9) (hp : ∀ ω, 0 ≤ p ω) :
    ¬ dual σ p I A J 0 := by
  intro hd
  exact (not_lt_of_ge (transfer_lower hi ha hj hne hsub hd hn hp)) small_transfer.1

theorem empty_tail {σ : Ω → (Fin 9 ≃ ι)} {p : Ω → ℝ}
    (hi : I.card = 3) (ha : A.card = 3) (hj : J.card = 6)
    (hne : I ≠ A) (hsub : I ⊆ J)
    (hd : dual σ p I A J eta) (hn : Fintype.card ι = 9) :
    probability p (fun ω => tail (σ ω)) I = 0 := by
  have h := forced hi ha hj hne hsub hd hn
  rw [sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left gap_pos.ne'

theorem signed_interval {σ : Ω → (Fin 9 ≃ ι)} {p : Ω → ℝ}
    (hi : I.card = 3) (ha : A.card = 3) (hj : J.card = 6)
    (hne : I ≠ A) (hsub : I ⊆ J)
    (hd : dual σ p I A J 0) (hn : Fintype.card ι = 9) :
    -1657202416/10^12 < probability p (fun ω => tail (σ ω)) I ∧
    probability p (fun ω => tail (σ ω)) I < -1657202415/10^12 := by
  have eq : probability p (fun ω => tail (σ ω)) I = -eta / gap := by
    rw [eq_div_iff gap_pos.ne',mul_comm,forced hi ha hj hne hsub hd hn,zero_sub]
  rw [eq]
  exact forced_bounds

theorem excluded_order {σ : Ω → (Fin 9 ≃ ι)} {p : Ω → ℝ}
    (hi : I.card = 3) (ha : A.card = 3) (hj : J.card = 6)
    (hne : I ≠ A) (hsub : I ⊆ J)
    (hd : dual σ p I A J eta) (hn : Fintype.card ι = 9)
    (hp : ∀ ω, 0 ≤ p ω) {w : Ω} (hw : tail (σ w) 3 = I) : p w = 0 := by
  have h := empty_tail hi ha hj hne hsub hd hn
  unfold probability at h
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hp i)
    (show 0 ≤ (if I = tail (σ i) I.card then (1:ℝ) else 0) by split <;> norm_num))] at h
  simpa [hi,hw] using h w (mem_univ w)

end PriorityCosts
