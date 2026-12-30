module

public import OrderedPhases.Binary

@[expose] public section

/-!
# Minimal length at fixed net count

The total row count is twice the length of an alternating word.
Its elementary lower bound is attained on every binary alphabet.
For general alphabets this lower bound need not be attained.
-/

namespace OrderedPhases

variable {X J D : Type*} [Fintype X] [DecidableEq X]

theorem length_bound (w : Word X) : ∑ x, (count w x).natAbs ≤ 2 * w.length := by
  induction w with
  | nil => simp [count,signed]
  | cons a w ih =>
    have hp (y : X) : ∑ x, ((Pi.single y 1 : X → ℤ) x).natAbs = 1 := by
      rw [Finset.sum_eq_single y]
      · simp
      · intro x _ h
        simp [Pi.single_eq_of_ne h]
      simp
    have he (x : X) : (count (a :: w) x).natAbs ≤
        ((Pi.single a.1 1 : X → ℤ) x).natAbs + ((Pi.single a.2 1 : X → ℤ) x).natAbs +
        (count w x).natAbs := by
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_right (Int.natAbs_sub_le _ _) _)
    have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => he x)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hp,hp] at h
    rw [List.length_cons]
    omega

abbrev Occurrences (m : X → ℕ) := Σ x, Fin (m x)

theorem sum_occurrences {n : ℕ} {m : X → ℕ} (e : Fin n ≃ Occurrences m) (x : X) :
    ∑ i, (Pi.single (e i).1 1 : X → ℤ) x = m x := by
  rw [Equiv.sum_comp e (fun a => (Pi.single a.1 1 : X → ℤ) x),Fintype.sum_sigma]
  simp [Pi.single_apply]

omit [DecidableEq X] in
theorem occurrences_card (m : X → ℕ) : Fintype.card (Occurrences m) = ∑ x, m x := by
  simp [Occurrences,Fintype.card_sigma]

theorem minimal_pairs (z : X → ℤ) (hz : ∑ x, z x = 0) :
    ∃ w : Word X, count w = z ∧ 2 * w.length = ∑ x, (z x).natAbs := by
  let pos (x : X) := (z x).toNat
  let neg (x : X) := (-z x).toNat
  let n := ∑ x, pos x
  have hn : n = ∑ x, neg x := by
    apply Int.ofNat_inj.mp
    rw [← sub_eq_zero]
    simp only [n,Nat.cast_sum,← Finset.sum_sub_distrib,pos,neg,Int.toNat_sub_toNat_neg,hz]
  let e : Fin n ≃ Occurrences pos :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,occurrences_card])
  let f : Fin n ≃ Occurrences neg :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,occurrences_card,hn])
  refine ⟨List.ofFn (fun i => ((e i).1,(f i).1)),?_,?_⟩
  · funext x
    rw [count,signed,List.map_ofFn,List.sum_ofFn,Finset.sum_apply]
    simp only [Function.comp_apply,Pi.sub_apply,Finset.sum_sub_distrib,
      sum_occurrences e,sum_occurrences f,pos,neg,Int.toNat_sub_toNat_neg]
  rw [List.length_ofFn,two_mul]
  calc
    n + n = (∑ x, pos x) + ∑ x, neg x := congrArg (n + ·) hn
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun x _ => Int.toNat_add_toNat_neg_eq_natAbs _)

theorem binary_minimal [Fintype D] [DecidableEq D] [Nonempty J] (L : J → X → D)
    (s t : D) (h : ∀ d, d = s ∨ d = t) {z : X → ℤ} (hz : z ∈ relations L) :
    ∃ w : Word X, Cancels L w ∧ count w = z ∧ 2 * w.length = ∑ x, (z x).natAbs ∧
      ∀ v : Word X, count v = z → w.length ≤ v.length := by
  obtain ⟨w,hw,hl⟩ := minimal_pairs z (total_zero hz)
  refine ⟨w,binary_cancel L s t h (hw.symm ▸ hz),hw,hl,fun v hv => ?_⟩
  have hb := length_bound v
  rw [hv,← hl] at hb
  omega

end OrderedPhases
