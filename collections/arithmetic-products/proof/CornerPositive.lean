import CornerDifference

/-!
# Positive critical Hausdorff measure in the injective directions

The first proof keeps the positive-mass conclusion inside the proof of
CompactSubsystemDimension.lower_dimH_of_real_frostman in #162. We then
apply the original cylinder estimates to the actual projected pieces.
-/

noncomputable section
namespace CornerProjection
open Set Metric MeasureTheory MeasureTheory.Measure Topology
open scoped ENNReal NNReal MeasureTheory
open MultiplicativeConvolutions CompactSubsystemCoding CompactSubsystemDimension

theorem positive_of_frostman (ν : Measure ℝ) (B : Set ℝ) (hB : 0<ν B)
    (s : ℝ≥0) (_hs : 0<s) {R : ℝ} (hR : 0<R) {C : ℝ≥0∞} (hC : 0<C) (hC₀ : C≠⊤)
    (hAtom : ∀ x,ν {x}=0)
    (hBall : ∀ x r,0<r → r≤R → ν (closedBall x r)≤C*ENNReal.ofReal (r^(s:ℝ))) :
    0 < μH[(s : ℝ)] B := by
  let μ := C⁻¹ • ν
  have hDom : μ≤μH[(s:ℝ)] := by
    refine le_hausdorffMeasure _ μ (ENNReal.ofReal R) (ENNReal.ofReal_pos.mpr hR) (fun T hT=>?_ )
    rw [show μ T=C⁻¹*ν T by simp only [μ,smul_apply,smul_eq_mul]]
    by_cases H : T.Nonempty
    · obtain ⟨x,hx⟩ := H
      by_cases h0 : ediam T=0
      · have hSub : T⊆{x} := by
          intro y hy
          have H := edist_le_ediam_of_mem hy hx
          rw [h0,nonpos_iff_eq_zero,edist_eq_zero] at H
          exact H
        rw [measure_mono_null hSub (hAtom x),mul_zero]
        exact zero_le _
      · have hFin : ediam T≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hT
        let r := (ediam T).toReal
        have hr : 0<r := ENNReal.toReal_pos h0 hFin
        have hrR : r≤R := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hT).trans_eq
          (ENNReal.toReal_ofReal hR.le)
        have hRe : ENNReal.ofReal r=ediam T := ENNReal.ofReal_toReal hFin
        have hSub : T⊆closedBall x r := by
          intro y hy
          have h := edist_le_ediam_of_mem hy hx
          rw [←hRe,edist_dist,ENNReal.ofReal_le_ofReal_iff hr.le] at h
          exact h
        calc
          _ ≤ C⁻¹*(C*ENNReal.ofReal (r^(s:ℝ))) :=
            mul_le_mul_right ((measure_mono hSub).trans (hBall x r hr hrR)) _
          _ = _ := by
            rw [←mul_assoc,ENNReal.inv_mul_cancel hC.ne' hC₀,one_mul]
            have H : (ENNReal.ofReal r)^(s:ℝ)=ENNReal.ofReal (r^(s:ℝ)) :=
              ENNReal.ofReal_rpow_of_nonneg hr.le s.2
            rw [hRe] at H
            exact H.symm
    · rw [Set.not_nonempty_iff_eq_empty.mp H,measure_empty,mul_zero]
      exact zero_le _
  exact (ENNReal.mul_pos (ENNReal.inv_pos.mpr hC₀).ne' hB.ne').trans_le
    (by simpa only [μ,smul_apply,smul_eq_mul] using hDom B)


namespace Ratio

variable (p : Ratio)

def addHead {m : ℕ} (i : Fin m) (w : ℕ → Fin m) : ℕ → Fin m
  | 0 => i
  | n+1 => w n

def letter (i : Fin 2) (x : ℝ) := p.bit i + p.d*x

theorem letter_mem (i : Fin 2) {x : ℝ} (hx : x ∈ p.K) : p.letter i x ∈ p.K := by
  obtain ⟨w,rfl⟩ := hx
  exact ⟨addHead i w,p.binary_step _⟩

theorem zero_mem : (0 : ℝ) ∈ p.K := by
  let w : ℕ → Fin 2 := fun _ => 0
  have h := p.binary_step w
  rw [show tail w = w from rfl, show p.bit (w 0) = 0 by simp [w,bit]] at h
  refine ⟨w,?_⟩
  exact (mul_eq_zero.mp (show (1-p.d) * p.binary.code w = 0 by linarith)).resolve_left
    (sub_pos.mpr p.lt_one).ne'

theorem one_mem : (1 : ℝ) ∈ p.K := by
  let w : ℕ → Fin 2 := fun _ => 1
  have h := p.binary_step w
  rw [show tail w = w from rfl, show p.bit (w 0) = 1-p.d by simp [w,bit]] at h
  refine ⟨w, sub_eq_zero.mp ?_⟩
  exact (mul_eq_zero.mp (show (1-p.d) * (p.binary.code w - 1) = 0 by linarith)).resolve_left
    (sub_pos.mpr p.lt_one).ne'

theorem bound {x : ℝ} (hx : x ∈ p.K) : 0 ≤ x ∧ x ≤ 1 := by
  obtain ⟨w,rfl⟩ := hx
  exact p.binary.code_mem w

theorem different_letters {i j : Fin 2} {x y : ℝ} (hx : x ∈ p.K) (hy : y ∈ p.K)
    (he : p.letter i x = p.letter j y) : i = j := by
  have hx₁ := mul_nonneg p.pos.le (p.bound hx).1
  have hx₂ := mul_le_mul_of_nonneg_left (p.bound hx).2 p.pos.le
  have hy₁ := mul_nonneg p.pos.le (p.bound hy).1
  have hy₂ := mul_le_mul_of_nonneg_left (p.bound hy).2 p.pos.le
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | norm_num [letter,bit] at he; linarith [p.small]

def digits : Fin 4 ≃ Fin 2 × Fin 2 := (finProdFinEquiv (m := 2) (n := 2)).symm

def image (t : ℝ) := proj t '' p.dust

theorem compact_image (t : ℝ) : IsCompact (p.image t) :=
  (p.compactK.prod p.compactK).image
    (show Continuous (proj t) from continuous_fst.add (continuous_const.mul continuous_snd))

theorem image_zero (t : ℝ) : 0 ∈ p.image t :=
  ⟨(0,0),⟨p.zero_mem,p.zero_mem⟩,by simp [proj]⟩

def liftDigit (j : Fin 4) (z : ℝ × ℝ) :=
  (p.letter (digits j).1 z.1, p.letter (digits j).2 z.2)

theorem lift_mem (j : Fin 4) {z : ℝ × ℝ} (hz : z ∈ p.dust) :
    p.liftDigit j z ∈ p.dust := ⟨p.letter_mem _ hz.1,p.letter_mem _ hz.2⟩

def offset (t : ℝ) (j : Fin 4) := p.bit (digits j).1 + t*p.bit (digits j).2
def piece (t : ℝ) (j : Fin 4) (x : ℝ) := p.offset t j + p.d*x

theorem commutes (t : ℝ) (i : Fin 4) (z : ℝ × ℝ) :
    p.piece t i (proj t z) = proj t (p.liftDigit i z) := by
  simp only [proj,piece,liftDigit,letter,offset]
  ring

theorem piece_mem (t : ℝ) (i : Fin 4) {x : ℝ} (hx : x ∈ p.image t) :
    p.piece t i x ∈ p.image t := by
  obtain ⟨z,hz,rfl⟩ := hx
  exact ⟨_,p.lift_mem i hz,(p.commutes t i z).symm⟩

theorem piece_ne {t : ℝ} (h : t ∉ p.collisions) {i j : Fin 4} (hij : i ≠ j)
    {x y : ℝ} (hx : x ∈ p.image t) (hy : y ∈ p.image t) :
    p.piece t i x ≠ p.piece t j y := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  rw [p.commutes,p.commutes]
  intro he
  have hi : InjOn (proj t) p.dust := not_not.mp h
  have eq := hi (p.lift_mem i hu) (p.lift_mem j hv) he
  apply hij
  apply digits.injective
  exact Prod.ext (p.different_letters hu.1 hv.1 (congrArg Prod.fst eq))
    (p.different_letters hu.2 hv.2 (congrArg Prod.snd eq))

theorem gap {t : ℝ} (h : t ∉ p.collisions) :
    ∃ g > (0 : ℝ), ∀ i j : Fin 4, i ≠ j → ∀ x ∈ p.image t, ∀ y ∈ p.image t,
      g ≤ dist (p.piece t i x) (p.piece t j y) := by
  let U : Set (Fin 4 × Fin 4) := {z | z.1 ≠ z.2}
  let B := U ×ˢ (p.image t ×ˢ p.image t)
  let f (z : (Fin 4 × Fin 4) × (ℝ × ℝ)) :=
    dist (p.piece t z.1.1 z.2.1) (p.piece t z.1.2 z.2.2)
  have compact : IsCompact B :=
    (Set.toFinite U).isCompact.prod ((p.compact_image t).prod (p.compact_image t))
  have cont : Continuous f := by
    apply continuous_prod_of_discrete_left.mpr
    intro z
    simp only [f,piece]
    fun_prop
  have ne : B.Nonempty := ⟨((0,1),(0,0)),show (0 : Fin 4) ≠ 1 by decide,
    p.image_zero t,p.image_zero t⟩
  obtain ⟨z,hz,minimal⟩ := compact.exists_isMinOn ne cont.continuousOn
  exact ⟨f z, dist_pos.mpr (p.piece_ne h hz.1 hz.2.1 hz.2.2),
    fun i j hij x hx y hy => minimal (a := ((i,j),x,y)) ⟨hij,hx,hy⟩⟩

def projectedCode (t : ℝ) : CodingData (p.image t) 4 where
  S j := {
    map := p.piece t j
    ratio := p.d
    stays := fun _ hx => p.piece_mem t j hx
    dist_mul := by
      intro x y
      rw [Real.dist_eq,Real.dist_eq,show p.piece t j x - p.piece t j y = p.d*(x-y)
        by unfold piece; ring,abs_mul,abs_of_pos p.pos] }
  center := 0
  center_mem := p.image_zero t
  compact := p.compact_image t
  β := p.d
  β_nonneg := p.pos.le
  β_lt_one := p.lt_one
  ratio_bounds := fun _ => ⟨p.pos.le,le_rfl⟩
  D := Metric.diam (p.image t)
  diameter_bound := fun _ hx _ hy => dist_le_diam_of_mem (p.compact_image t).isBounded hx hy

theorem injective_positive {t : ℝ} (h : t ∉ p.collisions) : 0 < p.critical t := by
  obtain ⟨g,hg,hs⟩ := p.gap h
  have he := p.exponent_pos (m := 4) (by decide)
  let a : ℝ≥0 := ⟨p.exponent 4,he.le⟩
  have ha : 0 < a := he
  let C := p.projectedCode t
  obtain ⟨R,D,hR,hd,hd',hat,hball⟩ := codedLaw_frostman C p.pos p.lt_one hg
    (fun _ => le_rfl) hs a ha (p.price (m := 4) (by decide)).ge
  exact positive_of_frostman (codedLaw C) (p.image t)
    (by rw [codedLaw_carries]; exact zero_lt_one) a ha hR hd hd' hat hball

end Ratio
end CornerProjection
