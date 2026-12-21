import CutOverlaps.PastTariffRate

/-! Turn one strict invariant-quotient gap into a short-word
certificate for a whole open neighbourhood of the line. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical
namespace CutOverlaps.Dictionary.Past
open Transfer Packet Components
variable {A K : Type*} [Fintype K] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)
open Phase
variable (u : Space K) {a d : ℕ} {β : ℝ}

include r in
omit [Nonempty A] in
theorem positive_clock : 0 < Natural.chi p s := by
  obtain ⟨x,hx⟩ := (Natural.time_limit r p).exists
  refine r.positive.trans_le (ge_of_tendsto hx ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [le_div_iff₀ (show 0 < (n:ℝ) by exact_mod_cast hn)]
  exact (Natural.duration r n x).1

theorem one_chart (hp : p.Positive) (hu : ‖u‖ = 1) (inv : invariantLine s u)
    {w D : ℝ} (pos : 0 < w) (less : w < D)
    (exactDim : Ball.Exact (p.law.map (sight r norm u)) D) :
    ∃ f : Chart A, viable p s w f ∧ ∀ v : Space K, ‖v‖ = 1 →
      dist u v ≤ period f.d → permits s c f.d f.price v := by
  obtain ⟨b,wb,bD⟩ := exists_between less
  have bpos := pos.trans wb
  have chi := positive_clock p r
  have e : Natural.chi p s < b * Natural.chi p s / w := by
    rw [lt_div_iff₀ pos,mul_comm]
    exact mul_lt_mul_of_pos_right wb chi
  obtain ⟨l,fast,room⟩ := exists_between e
  have pl := chi.trans fast
  have e' : w*l/b < Natural.chi p s := by
    rw [div_lt_iff₀ bpos,mul_comm w,mul_comm (Natural.chi _ _)]
    exact (lt_div_iff₀ pos).mp room
  obtain ⟨τ,slack,slow⟩ := exists_between e'
  have pt : 0 < τ := lt_trans (by positivity) slack
  have gap : w*l < b*τ := by
    rw [mul_comm b]
    exact (div_lt_iff₀ bpos).mp slack
  have H := tariff_rate p r norm u pt slow exactDim bD
  have L := depth_rate pl
  have F := (L.const_mul w).add H
  have h := F.eventually_lt_const (show w*l + (Information.sourceRate p - b*τ) <
    Information.sourceRate p by linarith only [gap])
  obtain ⟨j,hl,hc,hj⟩ := ((L.eventually_const_lt fast).and (h.and (eventually_gt_atTop 0))).exists
  have pj : 0 < (j:ℝ) := by exact_mod_cast hj
  have gt : (j:ℝ)*Natural.chi p s < depthAt l j := by
    rw [mul_comm]
    exact (lt_div_iff₀ pj).mp hl
  have pc : 0 < depthAt l j := Nat.cast_pos.mp ((mul_pos pj chi).trans gt)
  let f : Chart A := ⟨j,depthAt τ j,depthAt l j,hj,pc,tariff p r norm u (depthAt τ j) b,
    tariff_nonneg p r norm u hp hu inv (depthAt τ j) b⟩
  refine ⟨f,⟨gt,?_⟩,fun v hv dist => tariff_fits p r norm u hp hu hv inv dist b j⟩
  change w * ((depthAt l j:ℝ) / j) + averagePrice f.price p / j < _ at hc
  rw [←mul_div_assoc,←add_div,div_lt_iff₀ pj,mul_comm (Information.sourceRate p)] at hc
  exact hc.le

end CutOverlaps.Dictionary.Past
