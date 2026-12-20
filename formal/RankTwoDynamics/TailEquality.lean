import RankTwoDynamics.ConcentrationEquality
import RankTwoDynamics.Stability
import RankTwoDynamics.Winner

/-! Equality in the quadratic stability estimate, including the cases
of a diffuse remainder or a nonzero pair of leaders below half mass. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory

theorem tied_distance {a r : ℝ} (ha : 0 ≤ a) (hr : 2*a ≤ r) :
    chainOrPair r a a = r-2*a := by
  have hu : a ≤ r/2 := by linarith only [hr]
  unfold chainOrPair pairPrice
  rw [min_eq_left hu, min_eq_right (sub_le_self _ ha)]
  ring

theorem tail_forces_total {a b r p T : ℝ} (ho : b ≤ a)
    (hs : a+b ≤ r) (hl : a < r) (hp : r^2-a^2-b*(r-a) ≤ p)
    (ht : 0 ≤ T) (hr : T ≤ r) (hc : T ≤ 2*(r-a))
    (he : T^2 + r * chainOrPair r a b = 2*p) : T = r := by
  have h₀ := min_le_right (r-a) (pairPrice r a b)
  change chainOrPair r a b ≤ _ at h₀
  have h₁ : b ≤ r/2 := by linarith only [ho,hs]
  unfold pairPrice at h₀
  rw [min_eq_left h₁] at h₀
  rcases le_or_gt a (r/2) with ha | ha
  · rw [min_eq_left ha] at h₀
    have hv := mul_nonneg (sub_nonneg.mpr ho) (show 0 ≤ r-2*a by linarith only [ha])
    have hw := mul_le_mul_of_nonneg_left h₀ (ht.trans hr)
    rcases hr.eq_or_lt with ht' | ht'
    · exact ht'
    linarith only [he,hp,hv,hw,mul_pos (sub_pos.mpr ht') (add_pos_of_pos_of_nonneg (ht.trans_lt ht') ht)]
  rw [min_eq_right ha.le] at h₀
  have hd : chainOrPair r a b ≤ r-a := min_le_left _ _
  have hf := mul_le_mul_of_nonneg_left hd (sub_pos.mpr ha).le
  have hg := mul_le_mul_of_nonneg_left h₀ (sub_pos.mpr hl).le
  have hv := mul_pos (sub_pos.mpr hl) (sub_pos.mpr ha)
  linarith only [he,hp,hf,hg,hv,pow_le_pow_left₀ ht hc 2]

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (μ : ProbabilityMeasure X) (D : Dimension X) (op : Operations X)
  {x y : X} {S : Finset X} {a η : ℝ}

theorem top_leader_atom (ht : TopPair μ D x y) (hl : Leaders μ D S a η) :
    point μ x = a := by
  obtain ⟨z,hz⟩ := hl.populated
  exact le_antisymm (leader_max μ D hl ht.first)
    ((hl.mass z hz).ge.trans (ht.largest z (hl.internal hz)))

theorem top_leader_pair (ht : TopPair μ D x y) (hl : Leaders μ D S a η)
    (hm : 2 ≤ S.card) : point μ y = a := by
  obtain ⟨z,hz,ht'⟩ := Finset.exists_mem_ne hm x
  exact le_antisymm (leader_max μ D hl ht.second)
    ((hl.mass z hz).ge.trans (ht.next z (hl.internal hz) ht'))

theorem tied_tail_equal (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (ht : TopPair μ D x y) (hl : Leaders μ D S a η) (hm : 2 ≤ S.card) :
    op.remaining μ 0 ^ 2 + internal D μ *
      chainOrPair (internal D μ) (point μ x) (point μ y) = 2 * prob μ ↔
      internal D μ = (S.card : ℝ)*a := by
  have hx := top_leader_atom μ D ht hl
  have hy := top_leader_pair μ D ht hl hm
  have hp := point_pair_le μ D op hd ht.first ht.second ht.ne
  rw [hx,hy,← two_mul] at hp
  rw [multiple_tail μ D op hd h hl hm 0, op.iterate_zero, hx, hy,
    tied_distance hl.pos.le hp, ← leader_cross_eq μ D op hd h hl]
  constructor <;> intro he <;> linarith only [he]

theorem stable_tail_equal_zero (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (ht : TopPair μ D x y) :
    op.remaining μ 0 ^ 2 + internal D μ *
      chainOrPair (internal D μ) (point μ x) (point μ y) = 2 * prob μ ↔
      prob μ = 0 ∨ Diffuse μ D ∨ UniformInternal μ D := by
  rcases (prob_nonneg μ).eq_or_lt with hz | hp
  · refine ⟨fun _ => Or.inl hz.symm, fun _ => ?_⟩
    have hu := (stable_tail op μ D hd h 0 ht).1
    have hd' : 0 ≤ chainOrPair (internal D μ) (point μ x) (point μ y) :=
      le_min (sub_nonneg.mpr (point_le μ D ht.first)) (pairPrice_nonneg _ _ _)
    refine le_antisymm hu ?_
    rw [← hz, mul_zero]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (internal_nonneg D μ) hd')
  constructor
  · intro he
    by_cases ha : ∃ z ∈ interiorSet D, 0 < point μ z
    · obtain ⟨S,a,η,hl⟩ := leaders_exist μ D op hd ha
      have hm : 2 ≤ S.card := by
        by_contra hsmall
        have hc := Finset.card_pos.mpr hl.populated
        obtain ⟨A,hA,_,_,_,_,hT,_,_⟩ := winner_geometric μ D op hd h hl (by omega)
        have hx : point μ x < internal D μ := by
          rcases (point_le μ D ht.first).eq_or_lt with heq | hh
          · have hb := diagonal_bound D op μ hd h (top_crossing μ D h ht)
            rw [heq] at hb
            linarith only [hb, hp, sq_nonneg (point μ y)]
          exact hh
        have hu := tail_forces_total (ht.largest y ht.second)
          (point_pair_le μ D op hd ht.first ht.second ht.ne) hx
          (crossing_lower μ D op hd h ht.first ht.next)
          (op.remaining_nonneg μ 0) (tail_internal op μ D hd h 0)
          (tail_point μ D op hd h 0 ht.first) he
        have hw := hT 0
        rw [op.iterate_zero] at hw
        linarith only [hw, hu, hA]
      exact Or.inr (Or.inr ⟨S,a,η,hl,(tied_tail_equal μ D op hd h ht hl hm).mp he⟩)
    exact Or.inr (Or.inl (fun z hz => le_antisymm
      (not_lt.mp fun hh => ha ⟨z,hz,hh⟩) (point_nonneg μ z)))
  rintro (hz | hdif | ⟨S,a,η,hl,he⟩)
  · exact (hp.ne' hz).elim
  · rw [diffuse_tail μ D op hd h hdif, op.iterate_zero,
      diffuse_prob μ D op hd h hdif, hdif x ht.first, hdif y ht.second,
      tied_distance le_rfl (by simpa using internal_nonneg D μ)]
    ring
  have hm : 2 ≤ S.card := by
    by_contra hsmall
    have hc := Finset.card_pos.mpr hl.populated
    have hp' := (leader_cross_eq μ D op hd h hl).mpr he
    rw [show S.card = 1 by omega, Nat.cast_one, one_mul] at he
    rw [he, sub_self, mul_zero] at hp'
    exact hp.ne' hp'
  exact (tied_tail_equal μ D op hd h ht hl hm).mpr he

omit [OrderTop X] in
theorem remaining_rebase (n : ℕ) : op.remaining (op.iterate μ n) 0 = op.remaining μ n := by
  unfold Operations.remaining
  apply tsum_congr
  intro k
  rw [Nat.add_zero]
  change prob (op.iterate (op.iterate μ n) k) = prob (op.iterate μ (k+n))
  unfold Operations.iterate
  rw [Function.iterate_add_apply]

theorem stable_tail_equal (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (n : ℕ)
    (ht : TopPair (op.iterate μ n) D x y) :
    let ξ := op.iterate μ n
    op.remaining μ n ^ 2 + internal D ξ *
      chainOrPair (internal D ξ) (point ξ x) (point ξ y) = 2 * op.crossingProbability μ n ↔
      prob ξ = 0 ∨ Diffuse ξ D ∨ UniformInternal ξ D := by
  rw [← remaining_rebase μ op n]
  exact stable_tail_equal_zero _ D op hd h ht

end LinearRate.RankTwo
