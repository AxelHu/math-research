import CutOverlaps.PacketGainGuardMask

/-! Entropy chain rule in any order. The proof is independent
of the order chosen to exhibit the successful copies. -/

noncomputable section
open AnalyticOverlaps.Guard Finset
open scoped Classical
namespace DistinctPressure.PacketGain.Guarding

variable {I J U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
    (e : I ≃ (J → U)) (v : U)

omit [DecidableEq I] in
lemma flat_total [Nonempty I] : ∑ x : I, flat x = 1 := by
  rw [show (∑ x : I, flat x) = ∑ _ : I, (Fintype.card I:ℝ)⁻¹ from rfl]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]

variable [Nonempty I] [Nonempty U] [LinearOrder J] {E : I → Prop}

def entry (E : I → Prop) (j : J) :=
  fee (joint (condition flat E) (fun x => e x j) (mask e v (Set.Iio j))) flat

theorem chain (hp : 0 < probability flat E) (s : Finset J)
    (lower : ∀ j ∈ s, ∀ i < j, i ∈ s) :
    ∑ j ∈ s, entry e v E j ≤ history (condition flat E) flat (mask e v s) := by
  induction s using Finset.induction_on_max with
  | empty =>
    have h : mask e v (↑(∅ : Finset J)) = fun _ => e.symm (fun _ => v) := by
      funext x
      simp [mask]
    rw [sum_empty,h,history_const (condition_total hp) flat_total]
  | insert j s hi ih =>
    have less : (↑s : Set J) = Set.Iio j := by
      ext i
      refine ⟨hi i,fun lt => ?_⟩
      exact (mem_insert.mp (lower j (mem_insert_self _ _) i lt)).resolve_left lt.ne
    have down : ∀ a ∈ s, ∀ i < a, i ∈ s := fun a ha i lt =>
      show i ∈ (↑s : Set J) from less.symm ▸ (Set.mem_Iio.mpr (lt.trans (hi a ha)))
    have out : j ∉ s := fun h => (lt_irrefl _) (hi j h)
    have hw : ∀ x : I, 0 ≤ flat x := fun _ => (flat_pos _).le
    have see : ∃ f : I → U × I, ∀ i, f (mask e v (↑(insert j s)) i) =
        (e i j,mask e v (↑s) i) := by
      refine ⟨fun i => (e i j,mask e v (↑s) i),fun i => ?_⟩
      apply Prod.ext
      · simp [mask]
      apply (mask_eq e v _).mpr
      intro k hk
      simp [mask,show k ∈ s from hk]
    have add := fee_bounded (condition_nonneg hw hp) hw (condition_support _ _)
      ((condition_total hp).trans flat_total.symm) (fun i => e i j) (mask e v (↑s))
      (mask e v (↑(insert j s))) id flat_pos (independent e v out) see
    rw [sum_insert out]
    refine (add_le_add (le_refl _) (ih down)).trans ?_
    unfold entry
    rw [←less]
    exact add

theorem spend [Fintype J] (hp : 0 < probability flat E) :
    (∑ j, entry e v E j) ≤ -Real.log (probability flat E) :=
  (chain e v hp univ (fun _ _ _ _ => mem_univ _)).trans
    (history_event _ (fun i => (flat_pos i).le) flat_total hp)

end DistinctPressure.PacketGain.Guarding
