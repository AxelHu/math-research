import HolomorphicSpectra.Profiles

/-! # Stability of the critical parameters (§9, final subsection)

This file is conditional on the scalar gap geometry and on the finite, uniform
profile and initial-rate errors. It does not assume that any of the four
critical parameters is close to its limiting value.
-/

noncomputable section
namespace HolomorphicSpectra.CriticalParameters

/-- Inputs from the scalar criterion, contact, initial ray and slope bounds.
The first implication alone is needed from the description of the strict set.
The two upper bounds on the slopes are the ones in §9, final display. -/
structure Geometry (F B : ℝ → ℝ) (d u s η a₀ a₁ : ℝ) : Prop where
  gap : ∀ c, 0 < c → F c < B c → c < u
  line : ∀ c ∈ Set.Icc (0 : ℝ) u, B c = d - s*c
  contact : B u = F u
  leftRay : ∀ c ∈ Set.Ioo (0 : ℝ) u, B c - F c ≤ a₀*c
  rightRay : ∀ c ∈ Set.Ioo (0 : ℝ) u, B c - F c ≤ a₁*(u-c)
  leftCap : a₀ ≤ η-s
  rightCap : a₁ ≤ s

/-- The hypotheses do not involve the critical parameters. The same absolute
error bounds both profiles for every nonnegative order and the initial rate. -/
structure Approx (F B : ℝ → ℝ) (d r lam η ε : ℝ) : Prop where
  spatial : ∀ c, 0 ≤ c → |F c - Profile.trueValue d r (lam*c)| ≤ ε
  stationary : ∀ c, 0 ≤ c → |B c - Profile.trial d r (lam*c)| ≤ ε
  initial : |η-lam| ≤ ε

/-- A single constant and threshold cover every system with the given
profile parameters. In the paper the scalar geometry is available for d=1,2;
this analytic implication itself works for all real 0<r<d. -/
theorem stability {d r lam : ℝ} (hr : 0 < r) (hrd : r < d) (hl : 0 < lam) :
    ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ {F B : ℝ → ℝ} {u s η a₀ a₁ ε : ℝ},
      0 ≤ ε → ε ≤ δ → Geometry F B d u s η a₀ a₁ → Approx F B d r lam η ε →
      (d-r)/lam < u ∧
      |u-d/lam| ≤ C*ε ∧ |s-lam*(d-r)/d| ≤ C*ε ∧
      |a₀-lam*r/d| ≤ C*ε ∧ |a₁-lam*(d-r)/d| ≤ C*ε := by
  have hd := hr.trans hrd
  let p := (d-r)/lam
  let k := d/lam
  let t := lam*(d-r)/d
  let a := lam*r/d
  let w := k-p
  let g := (d-r)*r/d
  have hp : 0 < p := div_pos (sub_pos.mpr hrd) hl
  have hk : 0 < k := div_pos hd hl
  have ht : 0 < t := div_pos (mul_pos hl (sub_pos.mpr hrd)) hd
  have hg : 0 < g := div_pos (mul_pos (sub_pos.mpr hrd) hr) hd
  have hw : 0 < w := sub_pos.mpr ((div_lt_div_iff_of_pos_right hl).mpr (by linarith))
  have hzp : lam*p = d-r := mul_div_cancel₀ _ hl.ne'
  have htk : t*k = d-r := by dsimp [t,k]; field_simp
  have htw : t*w = g := by dsimp [t,w,k,p,g]; field_simp; ring
  have hap : a*p = g := by dsimp [a,p,g]; field_simp
  have hat : a = lam-t := by dsimp [a,t]; field_simp; ring
  have hfp : Profile.trueValue d r (lam*p) = r := by
    rw [hzp]; simp [Profile.trueValue]
  have heg : Profile.excess d r (lam*p) = g := by
    rw [hzp]; exact Profile.rising hd hr.le le_rfl
  have hbp : Profile.trial d r (lam*p) = r+g := by
    unfold Profile.excess at heg
    linarith only [heg,hfp]
  have hlineP : d-t*p = r+g := by
    dsimp [w] at htw
    linarith only [htw,htk]
  let L := 1/p
  let U := (1+L*k)/(t/2)
  let A := 1+2*L
  let R := L+8/w
  let C := U+L+A+R
  have hL : 0 < L := one_div_pos.mpr hp
  have hU : 0 < U := div_pos (by positivity) (half_pos ht)
  have hA : 0 < A := by dsimp [A]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have lp : L*p = 1 := one_div_mul_cancel hp.ne'
  have ut : U*(t/2) = 1+L*k := div_mul_cancel₀ _ (half_pos ht).ne'
  refine ⟨C,hC,min (g/4) (p*t/2),lt_min (by positivity) (by positivity),?_⟩
  intro F B u s η a₀ a₁ ε he heδ H E
  have eg : ε ≤ g/4 := heδ.trans (min_le_left _ _)
  have et : ε ≤ p*t/2 := heδ.trans (min_le_right _ _)
  have fp := E.spatial p hp.le
  have bp := E.stationary p hp.le
  rw [hfp, abs_le] at fp
  rw [hbp, abs_le] at bp
  have gu : F p < B p := by linarith only [fp.2,bp.1,eg,hg]
  have pu : p < u := H.gap p hp gu
  have hu := hp.trans pu
  have bl := H.line p ⟨hp.le,pu.le⟩
  have bu := H.line u ⟨hu.le,le_rfl⟩
  have fu := E.spatial u hu.le
  have zp_le : d-r ≤ lam*u := hzp ▸ (mul_le_mul_of_nonneg_left pu.le hl.le)
  have hfu : Profile.trueValue d r (lam*u) = r :=
    max_eq_left (by linarith only [zp_le])
  rw [hfu, abs_le] at fu
  have contact := H.contact
  have stp : |s-t| *p ≤ ε := by
    rw [← abs_of_pos hp, ← abs_mul, abs_le]
    constructor <;> linarith only [bp.1,bp.2,bl,hlineP]
  have st : |s-t| ≤ L*ε := by
    apply (le_div_iff₀ hp).mpr at stp
    simpa only [L,one_div,div_eq_inv_mul,mul_one] using stp
  have stHalf : |s-t| ≤ t/2 := by
    apply (le_div_iff₀ hp).mpr at stp
    exact stp.trans ((div_le_iff₀ hp).mpr (by linarith only [et]))
  have sLo : t/2 ≤ s := by linarith only [(abs_le.mp stHalf).1]
  have sHi : s ≤ 2*t := by linarith only [(abs_le.mp stHalf).2,ht]
  have cErr : |s*u-(d-r)| ≤ ε := by
    rw [abs_le]; constructor <;> linarith only [bu,contact,fu.1,fu.2]
  have kuk : |u-k| *(t/2) ≤ (1+L*k)*ε := calc
    |u-k| *(t/2) ≤ s*|u-k| := by
      rw [mul_comm s]; exact mul_le_mul_of_nonneg_left sLo (abs_nonneg _)
    _ = |s*(u-k)| := by rw [abs_mul,abs_of_pos ((half_pos ht).trans_le sLo)]
    _ = |(s*u-(d-r))+(t-s)*k| := by rw [← htk]; congr 1; ring
    _ ≤ |s*u-(d-r)| + |(t-s)*k| := abs_add_le _ _
    _ ≤ ε + (L*ε)*k := by
      rw [abs_mul, abs_of_pos hk,abs_sub_comm t s]
      exact add_le_add cErr (mul_le_mul_of_nonneg_right st hk.le)
    _ = (1+L*k)*ε := by ring
  have uk : |u-k| ≤ U*ε := by
    apply (le_of_mul_le_mul_right ?_ (half_pos ht) : |u-k| ≤ U*ε)
    calc
      |u-k| *(t/2) ≤ (1+L*k)*ε := kuk
      _ = (U*ε)*(t/2) := by rw [← ut]; ring
  have ray₀ := H.leftRay p ⟨hp,pu⟩
  have ray₁ := H.rightRay p ⟨hp,pu⟩
  have sPair := abs_le.mp st
  have a0lo : -(2*L*ε) ≤ a₀-a := by
    apply le_of_mul_le_mul_right ?_ hp
    have scale : (2*L*ε)*p = 2*ε := by calc
      (2*L*ε)*p = 2*ε*(L*p) := by ring
      _ = 2*ε := by rw [lp,mul_one]
    linarith only [bp.1,fp.2,ray₀,hap,scale]
  have a0 : |a₀-a| ≤ A*ε := by
    rw [abs_le]
    dsimp [A]
    constructor
    · linarith only [a0lo,he]
    · linarith only [H.leftCap,(abs_le.mp E.initial).2,sPair.1,hat,
        mul_nonneg hL.le he]
  have sep : w/4 ≤ u-p := by
    apply le_of_mul_le_mul_left ?_ (show 0 < 2*t by positivity)
    linarith only [mul_le_mul_of_nonneg_right sHi (sub_nonneg.mpr pu.le),
      bp.1,fu.2,contact,bu,bl,eg,htw]
  have a1def : (s-a₁)*(u-p) ≤ 2*ε := by
    linarith only [ray₁,fu.1,fp.2,contact,bu,bl]
  have a1def' : s-a₁ ≤ (8/w)*ε := by
    apply le_of_mul_le_mul_right ?_ (show 0 < w/4 by positivity)
    calc (s-a₁)*(w/4) ≤ (s-a₁)*(u-p) :=
          mul_le_mul_of_nonneg_left sep (sub_nonneg.mpr H.rightCap)
      _ ≤ 2*ε := a1def
      _ = ((8/w)*ε)*(w/4) := by field_simp; ring
  have a1 : |a₁-t| ≤ R*ε := by
    rw [abs_le]
    dsimp [R]
    constructor
    · linarith only [sPair.1,a1def']
    · linarith only [H.rightCap,sPair.2,mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 8) hw.le) he]
  have liftC {x y : ℝ} (h : x ≤ y*ε) (hy : y ≤ C) : x ≤ C*ε :=
    h.trans (mul_le_mul_of_nonneg_right hy he)
  exact ⟨pu, liftC uk (by dsimp [C]; linarith only [hL,hA,hR]),
    liftC st (by dsimp [C]; linarith only [hU,hA,hR]),
    liftC a0 (by dsimp [C]; linarith only [hU,hL,hR]),
    liftC a1 (by dsimp [C]; linarith only [hU,hL,hA])⟩

end HolomorphicSpectra.CriticalParameters
