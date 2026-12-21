import TerminalDensity.LocalAdd.Prefix

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.LocalAdd

namespace Samples
variable {s : Samples} {b q : ℝ} {k : ℕ}

theorem cum_eq_prim {B : ℕ → ℝ → ℝ} (hb : ∀ i, Profile (B i)) (p : ℕ) (x : ℝ) :
    cum p B x = prim (rate p B) x := by
  simpa only [cum_zero,sub_zero,prim] using cum_diff hb p 0 x

namespace View
variable (v : View s)

theorem prefix_cut (hb : s.Prefix b q) {x : ℝ} (hx : x ∈ Icc 0 b) (j : ℕ) :
    q*x ≤ cum s.p (fun i => v.A i j) x + cut j*x := by
  have hi := Track.total (fun i => v.pre_track i j) s.p
  have hc := (hi.conv x).add_const (cut j*x)
  rw [cum_eq_prim (fun i => v.ha i j)]
  by_contra! hlt
  obtain ⟨r,hr,hr'⟩ := exists_between hlt
  have hl := v.inc.tendsto_atTop.eventually (hb x hx r hr')
  have hn := (s.grow.comp v.inc.tendsto_atTop).eventually (eventually_gt_atTop 0)
  have ht := hc.eventually (gt_mem_nhds hr)
  obtain ⟨n,hn',he,hm⟩ := (hn.and (hl.and ht)).exists
  have hu := s.value_major (v.seq n) j hn' hx.1
  have hp (i : ℕ) : Profile (s.pre i j (v.seq n)) := arrayIn_profile _ _ _ _
  rw [cum_eq_prim hp] at hu
  exact (not_lt_of_ge (he.trans hu)) hm

theorem base (hb : s.Prefix b q) {x : ℝ} (hx : x ∈ Icc 0 b) :
    q*x ≤ cum s.p v.incoming x := by
  have ht := (cut_limit.mul_const x).const_add (cum s.p v.incoming x)
  rw [zero_mul,add_zero] at ht
  apply ge_of_tendsto' ht
  intro j
  apply le_trans (v.prefix_cut hb hx j)
  apply add_le_add _ le_rfl
  apply Finset.sum_le_sum
  intro i _
  exact intervalIntegral.integral_mono_on hx.1 ((v.ha i j).ii _ _)
    ((v.incoming_profile i).ii _ _) (fun y _ => v.incoming_upper i j y)

/-- The full rank input is constructed from finite arrays and the
primitive limit. No pointwise comparison is assumed at any centre. -/
def ranks (hk : 1 ≤ k) (hk' : k ≤ s.p) (hl : (k : ℝ)-1 < q) (hu : q ≤ k)
    (hb : 0 < b) (he : b ∈ used v.M) (hbase : s.Prefix b q) : Ranks where
  p := s.p
  k := k
  b := b
  q := q
  A := v.incoming
  B := v.B
  X := fun _ => v.X
  m := v.M
  kp := hk
  kmax := hk'
  qlo := hl
  qhi := hu
  pos := hb
  live := he
  rows := v.triad
  spatial _ := v.hx
  credit := v.credits.mono fun _ h _ => h
  cap_in := by
    filter_upwards [v.input_sum] with y hy
    intro _
    simpa only [rate,Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hy
  cap_out := by
    filter_upwards [v.output_sum] with y hy
    intro _
    simpa only [rate,Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hy
  ordered := v.ordered.mono fun _ h _ i j hij _ => h i j hij
  base _ hx := v.base hbase hx

theorem first (hk : 1 ≤ k) (hk' : k ≤ s.p) (hl : (k : ℝ)-1 < q) (hu : q ≤ k)
    (hb : 0 < b) (he : b ∈ used v.M) (hbase : s.Prefix b q) :
    let r := v.ranks hk hk' hl hu hb he hbase
    (k : ℝ)*prim v.M b + r.later + (2*q-s.p)*(prim r.covered b - prim v.M b) +
      2*prim r.extra b + s.p*prim v.X (2*b) ≤ s.p*b := by
  let r := v.ranks hk hk' hl hu hb he hbase
  have hf := r.first_occurrence
  change (k : ℝ)*prim v.M b + r.later + (2*q-s.p)*(prim r.covered b - prim v.M b) +
    2*prim r.extra b ≤ s.p*b - cum s.p (fun _ => v.X) (2*b) at hf
  simp only [cum,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hf
  exact le_sub_iff_add_le.mp hf

end View
end Samples

end TerminalDensity.LocalAdd
