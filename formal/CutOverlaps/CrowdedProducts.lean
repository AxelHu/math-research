import CutOverlaps.ProductCloud

/-! Consequence of a strict rate gap. At every positive
double-exponential exponent, all sufficiently large lengths
already contain an exponentially large set of different maps
of that diameter. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Products
open Components Angles Cells TestGeometry

variable {A 𝕜 D : Type*} [NontriviallyNormedField 𝕜] [Nonempty A] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {g : A → 𝕜 → 𝕜} {I : Set 𝕜}
    {n : ℕ} {t δ S a : ℝ} {p : Process A} {P : Cells (Path A)}
    (r : Realized g I D)

theorem from_report (nn : 0 ≤ t) (pos : 0 ≤ δ)
    (acc : Accurate r.system.inner n P δ)
    (gap : entropyOf p P + t < entropyOf p (originalLabel g I n)) :
    Cloud g I n t δ := by
  obtain ⟨x,high⟩ := many_products g I n P p nn gap
  refine ⟨row g I n P x,high,?_,?_⟩
  · intro F hF
    obtain ⟨y,_,rfl⟩ := (Finset.mem_filter.mp hF).2
    exact ⟨block 0 n y,fun _ => rfl⟩
  intro F hF G hG z
  obtain ⟨u,hu,rfl⟩ := (Finset.mem_filter.mp hF).2
  obtain ⟨v,hv,rfl⟩ := (Finset.mem_filter.mp hG).2
  rw [read_entry,read_entry]
  exact (r.system.close _ _ _ pos).mp (acc u v (by rwa [P.stable hv])) _ (r.contains z.property)

theorem at_rate (reports : ExpReports r.system.inner p S) (nn : 0 ≤ t)
    (gap : S+t < rateOf r.system.inner p) (positive : 0 < a) :
    ∀ᶠ n : ℕ in atTop, Cloud g I n (t*n) (tolerance ((2:ℝ)^(a*n))) := by
  obtain ⟨c,hc⟩ := exists_nat_gt a
  obtain ⟨err,limit,all⟩ := reports c (Nat.cast_pos.mp (positive.trans hc))
  have low : Tendsto (fun n => S+err n+t) atTop (𝓝 (S+t)) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds (x := S)).add limit).add (tendsto_const_nhds (x := t))
  filter_upwards [all,low.eventually_lt (r.rate p) gap,eventually_gt_atTop 0] with n ready high hn
  obtain ⟨Q,acc,cost⟩ := ready
  refine from_report (p := p) (P := Q) r (by positivity) (tolerance_pos _).le ?_ ?_
  · intro x y h
    refine (acc x y h).trans (tolerance_anti ?_)
    rw [magnitude,←Real.rpow_natCast,Nat.cast_mul]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg _))
  have h := (lt_div_iff₀ (by positivity : (0:ℝ) < n)).mp high
  linarith only [h,cost]

theorem crowded (reports : ExpReports r.system.inner p S) (gap : S < rateOf r.system.inner p) :
    Crowding g I := by
  obtain ⟨t,pos,lt⟩ := exists_between (sub_pos.mpr gap)
  exact ⟨t,pos,fun _ ha => at_rate r reports pos.le (by linarith only [lt]) ha⟩

end CutOverlaps.Products
