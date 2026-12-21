import TerminalDensity.LocalAdd.Visible

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.LocalAdd

namespace Samples
variable {s : Samples} {b q : ℝ} {k : ℕ}

/-- The signed coefficient applies on either side of the half-rank
threshold and is zero in the upper range. -/
def correction (p : ℕ) (q : ℝ) := max 0 ((p : ℝ)-2*q)

theorem View.bound (v : s.View)
    (hk : 1 ≤ k) (hk' : k ≤ s.p) (hl : (k : ℝ)-1 < q) (hu : q ≤ k)
    (hb : 0 < b) (he : b ∈ used v.M) (hbase : s.Prefix b q) :
    (k + correction s.p q)*prim v.M b + s.p*prim v.X (2*b) ≤
      (s.p + correction s.p q)*b := by
  let r := v.ranks hk hk' hl hu hb he hbase
  rcases le_total (s.p : ℝ) (2*q) with h | h
  · have hh := r.primary h
    change (k : ℝ)*prim v.M b ≤ s.p*b - cum s.p (fun _ => v.X) (2*b) at hh
    simp only [cum,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
    rw [correction,max_eq_left (sub_nonpos.mpr h)]
    linarith only [hh]
  have hh := r.signed h
  change (k + ((s.p : ℝ)-2*q))*prim v.M b - ((s.p : ℝ)-2*q)*b ≤
    s.p*b - cum s.p (fun _ => v.X) (2*b) at hh
  simp only [cum,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
  rw [correction,max_eq_right (sub_nonneg.mpr h)]
  linarith only [hh]

theorem finite_integrals
    (hk : 1 ≤ k) (hk' : k ≤ s.p) (hl : (k : ℝ)-1 < q) (hu : q ≤ k)
    (hb : 0 < b) (hv : s.Visible b) (hbase : s.Prefix b q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (k + correction s.p q)*prim (s.active n) b +
      s.p*prim (s.space n) (2*b) ≤ (s.p + correction s.p q)*b + ε := by
  by_contra he
  obtain ⟨v,hv'⟩ := s.view_frequently (not_eventually.mp he)
  have hc := ((v.ctr b).const_mul (k + correction s.p q)).add
    ((v.sp (2*b)).const_mul (s.p : ℝ))
  have hh := v.bound hk hk' hl hu hb (v.live hb hv) hbase
  have ht := ge_of_tendsto' hc fun n => le_of_not_ge (hv' n)
  linarith only [ht,hh,hε]

/-- A direct statement about sums of the original arrays.
It assumes no convergence of rank layers or of activity or spatial
profiles. The subsequence and every reflected inequality are derived. -/
theorem finite_bound
    (hk : 1 ≤ k) (hk' : k ≤ s.p) (hl : (k : ℝ)-1 < q) (hu : q ≤ k)
    (hb : 0 < b) (hv : s.Visible b) (hbase : s.Prefix b q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (k + correction s.p q)*complete (s.N n) (s.E n) b +
      s.p*complete (s.N n) (s.Y n) (2*b) ≤ (s.p + correction s.p q)*b + ε := by
  filter_upwards [s.grow.eventually (eventually_gt_atTop 0),
    finite_integrals hk hk' hl hu hb hv hbase hε] with n hn h
  have hm : Profile (s.active n) := arrayActive_profile _ (s.activity n)
  have hx : Profile (s.space n) := arrayActive_profile _ (s.scale n)
  apply le_trans _ h
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (prefix_minorant hn hb.le (hm.ii _ _) hm.nn fun _ => le_rfl)
      (add_nonneg (Nat.cast_nonneg k) (le_max_left 0 _)))
    (mul_le_mul_of_nonneg_left
      (prefix_minorant hn (by linarith : 0 ≤ 2*b) (hx.ii _ _) hx.nn fun _ => le_rfl)
      (Nat.cast_nonneg s.p))

end Samples

end TerminalDensity.LocalAdd
