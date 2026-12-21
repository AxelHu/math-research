import CutOverlaps.Ambiguity
import CutOverlaps.GridAnalysis

/-! Bounded ambiguity, localized to the event on which a
conditioning cell admits two answers. The list length controls
the entropy price, independently of the full alphabet. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] {X Y : Cells Ω} {q : ℕ}
    {B D : Set Ω}

def Lists (X Y : Cells Ω) (q : ℕ) :=
  ∀ x, ∃ t : Finset (Set Ω), t.card ≤ q ∧ ∀ y ∈ Y.atPoint x, X.atPoint y ∈ t

theorem Lists.weaken (h : Lists X Y q) {Z : Cells Ω} (zy : Z.refines Y) : Lists X Z q := by
  intro x
  obtain ⟨t,b,c⟩ := h x
  exact ⟨t,b,fun y hy => c y (zy x hy)⟩

theorem uniform_mass {I : Type*} (hq : 0 < q) {t : Finset I} (s : Finset I)
    (lt : t.card ≤ q) :
    (∑ i ∈ s, if i ∈ t then 1/(q:ℝ) else 0) ≤ 1 := by
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < q)).mpr
  rw [one_mul]
  exact_mod_cast (Finset.card_le_card
    (show s.filter (fun i => i ∈ t) ⊆ t from fun _ h => (Finset.mem_filter.mp h).2)).trans lt

variable (μ : Measure Ω) [IsFiniteMeasure μ]

theorem Lists.price (h : Lists X Y q) (hq : 0 < q) (mD : MeasurableSet D) :
    entropy μ D X Y ≤ μ.real D * bits (1/q) := by
  rw [entropy,Y.integral_sum μ mD (score_integrable μ _ _ _),←Y.mass_sum μ mD,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun U hU => ?_
  obtain ⟨x,hx⟩ := Y.represented hU
  obtain ⟨t,bound,cover⟩ := h x
  rw [hx] at cover
  rw [own_row μ X Y mD hU]
  let pred := fun V : Set Ω => if V ∈ t then 1/(q:ℝ) else 0
  have supported (V : Set Ω) (hV : V ∈ X.parts) (p : 0 < μ.real ((D ∩ U) ∩ V)) : V ∈ t := by
    rcases ((D ∩ U) ∩ V).eq_empty_or_nonempty with z|⟨y,hy⟩
    · rw [z,measureReal_empty] at p
      exact (lt_irrefl _ p).elim
    rw [←X.eq_of_mem hV hy.2]
    exact cover y hy.1.2
  have total := X.mass_sum μ (mD.inter (Y.part_meas hU))
  have a := gibbs_row X.parts (q := pred) (fun _ _ => measureReal_nonneg) total
    (fun V _ => by unfold pred; split <;> positivity)
    (uniform_mass hq X.parts bound)
    (fun V hV hp => by unfold pred; rw [if_pos (supported V hV hp)]; positivity)
  refine a.trans_eq ?_
  rw [←total,Finset.sum_mul]
  refine Finset.sum_congr rfl fun V hV => ?_
  rcases (show 0 ≤ μ.real ((D ∩ U) ∩ V) from measureReal_nonneg).eq_or_lt with z|p
  · rw [←z,zero_mul,zero_mul]
  simp only [pred,if_pos (supported _ hV p)]

theorem Lists.rare (h : Lists X Y q) (hq : 0 < q)
    (outside : ∀ x ∉ B, Y.atPoint x ⊆ X.atPoint x) :
    entropy μ univ X Y ≤ μ.real B * bits (1/q) := by
  have sub : ambiguous univ X Y ⊆ B := by
    intro x hx
    by_contra bad
    exact hx (inter_subset_right.trans (outside x bad))
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have nn := bits_nonneg (by positivity : (0:ℝ) ≤ 1/q)
    ((div_le_iff₀ (by positivity : (0:ℝ) < q)).mpr (by simpa only [one_mul] using hq'))
  rw [decode μ MeasurableSet.univ (ambiguous_measurable univ X Y) (own_decoder univ X Y),
    univ_inter]
  exact (h.price μ hq (ambiguous_measurable _ _ _)).trans
    (mul_le_mul_of_nonneg_right (measureReal_mono sub) nn)

end CutOverlaps.Cells
