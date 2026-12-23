import CutOverlaps.PlaceSelectPlan
import CutOverlaps.PlaceSelectScale

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

variable {v : Place} {S : Set ℂ} {G D E : Finset Mat}

theorem Chart.bins (q : Chart v) (p : ∀ X ∈ G, Signed X) :
    ∃ M : ℕ, ∀ r : Sample G,
      (∀ i ∈ r.U, Controlled v q.C (q.reading (r.X i))) →
      ∃ k : ℕ, ∃ V : Finset r.I, ∃ sub : V ⊆ r.U, (∀ i ∈ V, q.Bin k (r.X i)) ∧
        r.area ≤ loss r.n M * (r.part sub).area := by
  obtain ⟨M,pm,b⟩ := q.high G
  refine ⟨M+1,fun r g => ?_⟩
  have cover (i) (hi : i ∈ r.U) :
      ∃ k ∈ Finset.range (M*(r.n+1)), q.Bin k (r.X i) := by
    obtain ⟨k,a,e⟩ := exists_nat_pow_near (q.low (r.signed p i hi) (g i hi))
      (by norm_num : (1:ℝ) < 2)
    exact ⟨k,Finset.mem_range.mpr ((pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
      (a.trans_lt (b r.n _ (r.short i hi)))),a,e⟩
  obtain ⟨k,_,V,sub,gt,w⟩ := weight_class r.U (Finset.range (M*(r.n+1))) r.w
    (fun i k => q.Bin k (r.X i)) ⟨0,Finset.mem_range.mpr (by positivity)⟩ cover
  rw [Finset.card_range] at w
  exact ⟨k,V,sub,gt,w.trans (mul_le_mul_of_nonneg_right (loss_linear r.n M) (r.part sub).pos)⟩

theorem Chart.stage (q : Chart v) (p : ∀ X ∈ G, Signed X)
    (s : Step D E) (send : ∀ h ∈ positive E, q.transmits h)
    (solve : Solves G E (S ∩ {z | v z ≤ q.limit})) :
    ∃ d : ℕ, ∃ H : Finset Mat, (∀ h ∈ H, h ∈ positive D) ∧
      ∀ r : Sample G, r.Allowed D S →
        (∀ i ∈ r.U, Controlled v q.C (q.reading (r.X i))) → r.Wins H d := by
  obtain ⟨M,b⟩ := q.bins p
  obtain ⟨d,H,hh,run⟩ := solve
  refine ⟨M+d,H,fun h a => s.pos (hh h a),fun r h g => ?_⟩
  obtain ⟨k,V,sub,bins,cost⟩ := b r g
  refine Sample.Wins.lift (run (r.part sub) ?_) cost
  intro Z hz i hi j hj hit a c
  refine ⟨h.part sub s _ hz i hi j hj hit a c, ?_⟩
  exact mag_le.mp (q.hit (send Z hz)
    (fun i ht => g i (sub ht)) (fun i ht => r.signed p i (sub ht))
    ((bins i hi).compare (bins j hj)) ((bins j hj).compare (bins i hi)) hi hj hit) a c

end CutOverlaps.PlaceSelect
