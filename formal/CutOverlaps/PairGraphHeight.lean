import CutOverlaps.PairGraphDomain
import CutOverlaps.PairGraphSpread

/-! The cost of conjugating an algebraic graph estimate back to
the original metric is independent of its algebraic degree. -/

noncomputable section
open Set Metric Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Growth.Charted
open AnalyticOverlaps.Field Components Geometric Barrier

theorem absorb_graph (a D m : ℕ) {E : ℝ} (nn : 0 ≤ E) :
    (2:ℝ)^D * (2^D*E * 2^(a*loss m)) ≤ 2^((D+D+a)*loss m)*E := by
  have pos : 0 < loss m := by unfold loss jump; positivity
  have big : D+D+a*loss m ≤ (D+D+a)*loss m := by
    rw [add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ pos) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) big) nn)
  rw [pow_add,pow_add]
  exact le_of_eq (by ring)

variable {A : Type*} {g : A → ℂ → ℂ} {I J V Ω U : Set ℂ}
    {H : ℂ → ℂ} [CompactSpace I] [CompactSpace V]
    (r : RegularSystem g I J) (h : Coordinate Ω H) (sub : J ⊆ Ω)

include r h sub in
theorem graph_growth (live : I.Nonempty)
    (eq : Differences (fun a => rechart Ω H (g a)) U)
    (smooth : ∀ n w, AnalyticOnNhd ℂ (composeMaps (fun a => rechart Ω H (g a)) n w) U)
    (t : RegularSystem g I V) (inc : V ⊆ J) {a : ℕ} (all : Spread (H '' I) (H '' V) U a) :
    HeightGrowth t := by
  obtain ⟨D,bound⟩ := metric r h sub live
  obtain ⟨B,yes⟩ := eq
  obtain ⟨b,pos,cost⟩ := Barrier.budget (D+D+a) B
  refine ⟨b,pos,?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hn
  intro u v positive
  let F := fun a => rechart Ω H (g a)
  let f := fun z => composeMaps F N u z - composeMaps F N v z
  have diff : DifferentiableOn ℂ f U := ((smooth N u).sub (smooth N v)).differentiableOn
  have control (z) (hz : z ∈ H '' I) : ‖f z‖ ≤ 2^D*difference t.inner N u v := by
    obtain ⟨y,hy,rfl⟩ := hz
    unfold f F
    rw [←dist_eq_norm,words r h sub N u (r.sub hy),words r h sub N v (r.sub hy)]
    exact (bound _ (r.stays N u (r.sub hy)) _ (r.stays N v (r.sub hy))).1.trans
      (mul_le_mul_of_nonneg_left ((t.close _ _ _ positive.le).mp le_rfl _ hy) (by positivity))
  have out : difference t.outer N u v ≤
      2^((D+D+a)*loss ((B+1)^N)) * difference t.inner N u v := by
    rw [difference,Action.sup_le (mul_nonneg (by positivity) positive.le)]
    intro z
    rw [Subtype.dist_eq,t.outer_value,t.outer_value]
    have hz := inc z.property
    have spread := all _ f (yes N hn u v) diff _ (by positivity) control _
      (mem_image_of_mem H z.property)
    unfold f F at spread
    rw [←dist_eq_norm,words r h sub N u hz,words r h sub N v hz] at spread
    exact (bound _ (r.stays N u hz) _ (r.stays N v hz)).2.trans
      ((mul_le_mul_of_nonneg_left spread (by positivity)).trans
        (absorb_graph _ D _ positive.le))
  have outer := positive.trans_le (inner_le_outer t.extension N u v)
  refine (Growth.logarithm outer positive out).trans ?_
  rw [magnitude]
  exact_mod_cast cost N hn

end CutOverlaps.Growth.Charted
