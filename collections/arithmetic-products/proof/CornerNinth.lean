import CornerChart

/-! The critical visibility step. The patch bound survives summation
since the number of pairs of ternary prefixes is exactly the inverse
scale. Monotone unions avoid all measurability choices on the slopes. -/
noncomputable section
namespace CornerProjection
open Set Filter MeasureTheory MeasureTheory.Measure Metric Topology
open scoped ENNReal NNReal MeasureTheory

namespace Ratio
variable (p : Ratio)

theorem ribbon_shrinks (R : ℝ) (hR : 0 < R) (ε : ℝ) : Monotone (p.thin R ε) := by
  intro i j hij t ht
  have h : p.ribbon R j t ⊆ p.ribbon R i t := by
    apply thickening_mono
    have hh : 0 < factor R + 1 := by unfold factor; positivity
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p.pos.le p.lt_one.le hij) hh.le
  exact (measure_mono h).trans ht

theorem eventually_thin (R : ℝ) {t ε : ℝ} (hε : 0 < ε) (ht : volume (p.tangent t) = 0) :
    ∃ n, t ∈ p.thin R ε n := by
  have hh : volume (p.tangent t) < ENNReal.ofReal ε := by rw [ht]; exact ENNReal.ofReal_pos.mpr hε
  obtain ⟨U,hU,ho,h⟩ := (p.tangent t).exists_isOpen_lt_of_lt _ hh
  obtain ⟨δ,hδ,hs⟩ := (p.tangent_compact t).exists_thickening_subset_open ho hU
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one p.pos.le p.lt_one).const_mul (factor R+1)
  rw [mul_zero] at hp
  obtain ⟨n,hn⟩ := (hp.eventually_lt_const hδ).exists
  exact ⟨n, (measure_mono ((thickening_mono hn.le _).trans hs)).trans h.le⟩

theorem thin_price (hd : p.d = 1/9) {R : ℝ} (hr : 0 < R) {n : ℕ}
    (hn : R*p.d^n < 1/2) (ε : ℝ) :
    volume (p.strip R ∩ p.thin R ε n) ≤ ENNReal.ofReal (2*R*ε) := by
  have sub : p.strip R ∩ p.thin R ε n ⊆ ⋃ b, p.patch R n b ∩ p.thin R ε n := by
    rintro t ⟨⟨_,⟨u,rfl⟩,h₁,h₂,⟨v,hv⟩⟩,ht⟩
    exact mem_iUnion.mpr ⟨(first n u,first n v),⟨u,v,rfl,rfl,h₁,h₂,hv.symm⟩,ht⟩
  refine (measure_mono sub).trans ((measure_iUnion_fintype_le volume _).trans ?_)
  refine (Finset.sum_le_sum (fun b _ => p.patch_price hr hn ε b)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,← ENNReal.ofReal_nsmul,nsmul_eq_mul]
  congr 1
  calc
    _ = ((Fintype.card (Tile n):ℝ) * p.d^n)*(2*R*ε) := by ring
    _ = _ := by rw [p.nine_price hd,one_mul]

theorem null_on_strip (hd : p.d = 1/9) {R : ℝ} (hr : 0 < R) :
    volume (p.strip R ∩ {t | volume (p.tangent t) = 0}) = 0 := by
  have bound (ε : ℝ) (hε : 0 < ε) :
      volume (p.strip R ∩ {t | volume (p.tangent t) = 0}) ≤ ENNReal.ofReal (2*R*ε) := by
    have sub : p.strip R ∩ {t | volume (p.tangent t) = 0} ⊆
        ⋃ n, p.strip R ∩ p.thin R ε n := by
      rintro t ⟨ht,hh⟩
      obtain ⟨n,hn⟩ := p.eventually_thin R hε hh
      exact mem_iUnion.mpr ⟨n,ht,hn⟩
    have mono : Monotone (fun n => p.strip R ∩ p.thin R ε n) :=
      fun _ _ h => inter_subset_inter (Set.Subset.refl _) (p.ribbon_shrinks R hr ε h)
    apply (measure_mono sub).trans
    apply le_of_tendsto (tendsto_measure_iUnion_atTop mono)
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one p.pos.le p.lt_one).const_mul R
    rw [mul_zero] at hp
    exact (hp.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)).mono
      (fun n hn => p.thin_price hd hr hn ε)
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one p.pos.le p.lt_one).const_mul (2*R)
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (2*R*p.d^n)) atTop (𝓝 0) := by
    simpa using (ENNReal.continuous_ofReal.tendsto _).comp hp
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' ht fun n => bound _ (pow_pos p.pos n))

theorem ninth : p.NinthVisibility := by
  intro hd
  have ha := p.tangent_ae hd
  rw [ae_iff] at ha
  have sub : p.collisions ⊆ {t | ¬ (t ∈ p.collisions → volume (p.tangent t) = 0)} ∪
      ⋃ m : ℕ, p.strip ((m:ℝ)+1) ∩ {t | volume (p.tangent t) = 0} := by
    intro t ht
    by_cases hh : volume (p.tangent t) = 0
    · obtain ⟨x,hx,hne,htx⟩ := (p.collision_iff _).mp ht
      obtain ⟨m,hm⟩ := exists_nat_gt (max (1 / |x|) |t|)
      obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hm
      have hw : 1/|x| ≤ (m:ℝ)+1 := by linarith
      exact Or.inr (mem_iUnion.mpr ⟨m,⟨x,hx,(div_le_iff₀ (abs_pos.mpr hne)).mp hw,
        by linarith,htx⟩,hh⟩)
    exact Or.inl (fun h => hh (h ht))
  exact measure_mono_null sub (measure_union_null ha
    (measure_iUnion_null fun m => p.null_on_strip hd (by positivity)))

end Ratio
end CornerProjection
