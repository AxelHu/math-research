import EntropySubgroups.Loss.Alternatives
import EntropySubgroups.Loss.Balance
import EntropySubgroups.Loss.Scales

/-!
# A uniform strict gap for cyclic quotients

The scales may be chosen separately to realise prescribed entropies.
In the comparison step order the scales, independently of the
order of the two entropy values.
-/

noncomputable section
open Real
namespace EntropySubgroups.Loss
open Theta Residue Section Profile

def OrderedBound (c C : ℝ) : Prop :=
  ∀ (p : ℕ) [NeZero p] (s t R : ℝ), 0 < s → 0 < t → t ≤ s → 0 ≤ R →
    min (max (h p s) (h p t)) (log p - max (h p s) (h p t)) ≤ R →
    Hsum (mass p s) (mass p t) + discount c C (h p s) (h p t) R ≤
      bench (h p s) (h p t)

theorem ordered : ∃ c C : ℝ, 0 < c ∧ c ≤ 1/32 ∧ 0 < C ∧ OrderedBound c C := by
  obtain ⟨k,K,hk,hK,htheta⟩ := log_gap
  obtain ⟨L,hL,hcase⟩ := scale_dichotomy
  let c := min (k/16) (1/64)
  let C := K*L^2+L^2
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1/32 := (min_le_right _ _).trans (by norm_num)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨c,C,hc,hc',hC,?_⟩
  intro p inst s t R hs ht hts hR hend
  let r := √(s^2+t^2)
  have hr : 0 < r := by unfold r; positivity
  have he : r^2 = s^2+t^2 := sq_sqrt (by positivity)
  let a := s^2/r^2
  let b := t^2/r^2
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hab : a+b=1 := by
    unfold a b
    rw [← add_div, ← he, div_self (by positivity)]
  have hres := two_reserves (a := a) (b := b) p hs ht hts hr he rfl rfl hk htheta
  rcases le_total (min a b) (exp (-(2*|h p s-h p t|))/8) with hsmall | hbig
  · have hx := blend_gap ha hb hab hsmall
    refine le_trans (add_le_add ?_ (discount_le hc hc' hC)) hx
    exact (le_add_of_nonneg_right (by positivity)).trans hres
  · have hcost := cost_lower hs (by positivity : 0 ≤ 1+(p:ℝ)/s) hk hK
      (show c ≤ k/16 from min_le_left _ _) (min_le_right _ _)
      (show K*L^2 ≤ C from le_add_of_nonneg_right (sq_nonneg _))
      (show L^2 ≤ C from le_add_of_nonneg_left (by positivity))
      (hcase p s t R hs ht hts hR hend) (hbig.trans (min_le_right _ _))
    exact (add_le_add le_rfl hcost).trans (hres.trans (blend_le ha hb hab))

theorem sum_commute {G : Type*} [AddCommGroup G] [Fintype G] (X Y : G → ℝ) :
    Hsum X Y = Hsum Y X := by
  have he : conv X Y = conv Y X := by
    ext a
    unfold conv
    refine Fintype.sum_equiv (Equiv.subLeft a) _ _ fun x => ?_
    change X x * Y (a - x) = Y (a - x) * X (a - (a - x))
    rw [sub_sub_cancel, mul_comm]
  exact congrArg H he

theorem cyclic_pair {c C : ℝ} (ho : OrderedBound c C) (p : ℕ) [NeZero p]
    {u v R : ℝ} (hu : 0 < u) (hu' : u < log p) (hv : 0 < v) (hv' : v < log p)
    (hR : 0 ≤ R) (hend : min (max u v) (log p - max u v) ≤ R) :
    ∃ X Y : ZMod p → ℝ, IsLaw X ∧ IsLaw Y ∧ H X = u ∧ H Y = v ∧
      Hsum X Y + discount c C u v R ≤ bench u v := by
  obtain ⟨s,hs,rfl⟩ := exists_h_eq p hu hu'
  obtain ⟨t,ht,rfl⟩ := exists_h_eq p hv hv'
  refine ⟨mass p s,mass p t,mass_isLaw p hs,mass_isLaw p ht,rfl,rfl,?_⟩
  rcases le_total t s with hh | hh
  · exact ho p s t R hs ht hh hR hend
  · rw [sum_commute, discount_comm, bench_comm]
    rw [max_comm (h p s)] at hend
    exact ho p t s R ht hs hh hR hend

end EntropySubgroups.Loss
