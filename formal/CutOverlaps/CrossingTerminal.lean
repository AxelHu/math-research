import CutOverlaps.CrossingBudget

/-! Uniform reduction to one stationary cut. Both the spelling
length and the admissible deterministic cut can depend on the
profile depth. The directional margin is fixed first. -/
noncomputable section
open MeasureTheory Finset Filter MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary
open Transfer Layout Lags

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] [Fintype K] {p : Process A} (hp : p.Positive)
    {s : A → RatioMark K} (r : ClockRange s) (c : A → Space K)

open Packet
variable {α δ : ℝ}

theorem StationaryCut.finiteProfile.trueShortfall (norm : normalized s c)
    (ha : 0 ≤ α) (hd : 0 ≤ δ)
    (front : StationaryCut.finiteProfile p s c α δ) :
    TrueShortfall hp r c α δ := by
  intro ε pos
  let D := ⌈r.hi⌉₊
  let L := (D:ℝ)+1
  let η := ε/(5*L)
  have hl : 0 < L := by unfold L; positivity
  have he : 0 < η := by unfold η; positivity
  obtain ⟨k₀,_,fee⟩ := Frames.Pace.stretch (inverseFee K D) he
  filter_upwards [front η he,eventually_ge_atTop k₀] with k hlarge hk
  obtain ⟨B,fixed⟩ := hlarge
  have f : inverseFee K D ≤ η*k :=
    fee.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) he.le)
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop 1,
    eventually_ge_atTop ⌈(B*(α+2*δ))/η⌉₊] with n long hn late N m S a _ θ
  refine ⟨fun j => a.crossingRow s c (a.laws hp) j θ,?_⟩
  apply (a.geometric_account r c hp norm ha hd he long fixed θ).trans
  have mN : (m:ℝ) ≤ N := by
    have g := sum_le_sum (s := univ) fun j _ => hn.trans (a.short j)
    rw [a.total,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at g
    exact_mod_cast g
  have l := a.length_cut (B*(α+2*δ)) he late
  have h : (N+m:ℝ)*(η*k+inverseFee K D) + m*(B*((α+2*δ)*k)) ≤
      5*η*k*N := by
    have g := mul_le_mul (add_le_add le_rfl mN) (add_le_add le_rfl f)
      (add_nonneg (show 0 ≤ η*k by positivity) (abs_nonneg _))
      (show 0 ≤ (N:ℝ)+N by positivity)
    linarith only [g,mul_le_mul_of_nonneg_right l (Nat.cast_nonneg k)]
  refine (mul_le_mul_of_nonneg_left h hl.le).trans_eq ?_
  have e : 5*L*η = ε := mul_div_cancel₀ ε (show 0 < 5*L by positivity).ne'
  linarith only [congrArg (fun z : ℝ => z*k*N) e]

theorem StationaryCut.finiteProfile.absolute [Nonempty K] (norm : normalized s c)
    (ha : 0 ≤ α) (exactDim : Ball.Exact (Natural.image r norm p) α)
    (zero : rateOf s p ≤ 0) (hd : 0 < δ)
    (front : StationaryCut.finiteProfile p s c α δ) : AbsoluteRare hp r c :=
  TrueShortfall.absolute hp r c norm ha exactDim zero hd
    (StationaryCut.finiteProfile.trueShortfall hp r c norm ha hd.le front)

end CutOverlaps.Dictionary
