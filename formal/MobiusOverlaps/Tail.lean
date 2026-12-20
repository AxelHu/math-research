import MobiusOverlaps.BadTail

/-! One threshold works simultaneously for every prescribed word
of length a and every deterministic prefix length b. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace MobiusOverlaps.Cuts.Process

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype A] [Nonempty A] (p : Process A)

theorem tail (hp : p.Positive) (a : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ b : ℕ,
      p.law.real (prefixEvent (b := b) (fun u => ¬ p.good a κ u)) ≤ η := by
  obtain ⟨v₀,_,minim⟩ := Finset.exists_min_image (Finset.univ : Finset (Word A a))
    (fun v => p.law.real (cylinder 0 v)) Finset.univ_nonempty
  have pos := p.cylinder_pos hp v₀
  let N : ℝ := Fintype.card (Word A a)
  have hn : 0 < N := by unfold N; positivity
  obtain ⟨δ,hd,h⟩ := (p.one_cut (fun b : ℕ => (b:ℤ))).small
    (mul_pos (div_pos hη hn) pos)
  let κ := min (1/2 : ℝ) δ
  have hk : 0 < κ := lt_min (by norm_num) hd
  refine ⟨κ,hk,(min_le_left _ _).trans_lt (by norm_num),fun b => ?_⟩
  let E (v : Word A a) := prefixEvent (b := b) (p.rare κ v)
  have each (v : Word A a) : p.law.real (E v) ≤ η/N := by
    have e := h b _ ((prefix_measurable (p.rare κ v)).inter (cylinder_measurable b v))
      ((p.rare_small hk.le v b).trans (min_le_right _ _))
    rw [p.independent_tail] at e
    apply le_of_mul_le_mul_right _ (p.cylinder_pos hp v)
    exact e.le.trans (mul_le_mul_of_nonneg_left (minim v (Finset.mem_univ _))
      (div_pos hη hn).le)
  have sub : prefixEvent (b := b) (fun u => ¬ p.good a κ u) ⊆ ⋃ v : Word A a, E v := by
    intro x hx
    change ¬ ∀ v : Word A a, κ * p.law.real (cylinder 0 (block 0 b x)) ≤
      p.law.real (cylinder 0 (block 0 b x) ∩ cylinder b v) at hx
    push Not at hx
    obtain ⟨v,hv⟩ := hx
    exact mem_iUnion.mpr ⟨v,hv⟩
  refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le E).trans ?_)
  refine (Finset.sum_le_sum fun v _ => each v).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact (mul_div_cancel₀ η hn.ne').le

end MobiusOverlaps.Cuts.Process
