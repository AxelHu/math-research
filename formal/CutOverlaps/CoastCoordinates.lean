import RealMultipliers.Affine
import RealMultipliers.Coordinates
import RealMultipliers.Disk
import RealMultipliers.Tangent

/-! The three quadratic and linear maps with a common fixed point on the unit disk. -/

noncomputable section
open Set Metric Filter Topology Function RealMultipliers
open scoped Classical
namespace CutOverlaps.DiskExamples

open RealMultipliers.Example RealMultipliers.Example.Letter

def coefficient : Letter → ℂ
  | R => 0
  | F => 1
  | G => Complex.I

def triple (i : Letter) (z : ℂ) := z/3 + coefficient i * z^2/12

@[simp] theorem fixes (i : Letter) : triple i 0 = 0 := by simp [triple]

theorem center : (0:ℂ) ∈ disk := by simp

theorem linear (z : ℂ) : triple R z = z/3 := by simp [triple,coefficient]

theorem separation (i : Letter) {x y : ℂ} (hx : x ∈ disk) (hy : y ∈ disk) :
    (1/6:ℝ)*dist x y ≤ dist (triple i x) (triple i y) ∧
    dist (triple i x) (triple i y) ≤ (1/2:ℝ)*dist x y := by
  have coef : ‖coefficient i‖ ≤ 1 := by cases i <;> simp [coefficient]
  have small : ‖coefficient i * (x+y) / 12‖ ≤ 1/6 := by
    rw [norm_div,norm_mul]
    norm_num
    have a := (mul_le_of_le_one_left (norm_nonneg (x+y)) coef).trans (norm_add_le x y)
    linarith only [a,mem_disk.mp hx,mem_disk.mp hy]
  have lo := norm_sub_norm_le (1/3:ℂ) (-(coefficient i * (x+y) / 12))
  rw [sub_neg_eq_add,norm_neg] at lo
  have hi := norm_add_le (1/3:ℂ) (coefficient i * (x+y) / 12)
  norm_num at lo hi small
  have factor : triple i x - triple i y =
      (1/3 + coefficient i * (x+y)/12) * (x-y) := by unfold triple; ring
  rw [dist_eq_norm,dist_eq_norm,factor,norm_mul]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith only [lo,small]) (norm_nonneg _),
    mul_le_mul_of_nonneg_right (by linarith only [hi,small]) (norm_nonneg _)⟩

theorem embeds (i : Letter) : Embeds disk (triple i) := by
  have sub : closure (triple i '' disk) ⊆ disk := by
    refine (closure_minimal ?_ isClosed_closedBall).trans
      (closedBall_subset_ball (by norm_num : (1/2:ℝ) < 1))
    rintro _ ⟨z,hz,rfl⟩
    have h := (separation i hz center).2
    rw [fixes] at h
    exact mem_closedBall.mpr (h.trans (mul_le_of_le_one_right (by norm_num)
      (mem_ball.mp hz).le))
  refine ⟨fun x hx => sub (subset_closure (mem_image_of_mem _ hx)),?_,?_,sub⟩
  · intro x hx y hy eq
    have h := (separation i hx hy).1
    rw [eq,dist_self] at h
    exact dist_le_zero.mp (by linarith only [h])
  intro z _
  unfold triple
  fun_prop

theorem ratio (i : Letter) : HasDerivAt (triple i) (1/3) 0 := by
  have h := ((hasDerivAt_id' (0:ℂ)).div_const 3).add
    ((((hasDerivAt_id' (0:ℂ)).pow 2).const_mul (coefficient i)).div_const 12)
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero, zero_mul, zero_div, add_zero,
    Pi.add_def, triple] using h

end CutOverlaps.DiskExamples
end

/-! Normalized Koenigs coordinates and the uniform compact bounds before and after the chart. -/

noncomputable section
open Set Metric Filter Topology Function RealMultipliers
open scoped Classical
namespace CutOverlaps.DiskExamples

variable {ι : Type*} {Ω : Set ℂ} {φ : ι → ℂ → ℂ}

def Estimates (Ω : Set ℂ) (φ : ι → ℂ → ℂ) : Prop :=
  ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    (∃ B : ℝ, 0 < B ∧ ∀ w : List ι, w ≠ [] → ∀ x ∈ Ω, ∀ y ∈ Ω,
      dist (word φ w x) (word φ w y) ≤ B * q^w.length) ∧
    ∀ K ⊆ Ω, IsCompact K → ∃ M C : ℝ, 0 < M ∧ 0 < C ∧
      ∀ w : List ι, ∀ x ∈ K, 0 < ‖deriv (word φ w) x‖ ∧
        ‖deriv (word φ w) x‖ ≤ M * q^w.length ∧
        ‖deriv (deriv (word φ w)) x / deriv (word φ w) x‖ ≤ C

variable [Finite ι] (F : Family Ω φ)
include F

theorem estimates : Estimates Ω φ := by
  obtain ⟨q,pos,small,diameter,decay⟩ := F.uniform_decay
  refine ⟨q,pos,small,diameter,?_⟩
  intro K sub compact
  obtain ⟨M,pm,first⟩ := decay K sub compact
  obtain ⟨C,pc,second⟩ := F.distortion compact sub
  exact ⟨M,C,pm,pc,fun w x hx =>
    ⟨norm_pos_iff.mpr (F.word_regular w (sub hx)),first w x hx,second w x hx⟩⟩

theorem coordinate :
    Estimates Ω φ ∧ ∀ w : List ι, w ≠ [] →
      ∃ x ∈ Ω, word φ w x = x ∧ (∀ y ∈ Ω, word φ w y = y → y = x) ∧
        Attracting Ω (word φ w) x ∧ ∃ h : ℂ → ℂ,
          AnalyticOnNhd ℂ h Ω ∧ InjOn h Ω ∧ Bornology.IsBounded (h '' Ω) ∧
          h x = 0 ∧ deriv h x = 1 ∧ (∀ z ∈ Ω, h (word φ w z) = deriv (word φ w) x * h z) ∧
          Estimates (h '' Ω) (conjugate h (invFunOn h Ω) φ) := by
  refine ⟨estimates F,?_⟩
  intro w hw
  have e := F.embeds w hw
  obtain ⟨x,⟨hx,fixed⟩,unique⟩ := e.unique_fixed F.domain
  have a := e.attracting F.domain hx fixed
  have bd := e.bounded_chart F.domain hx fixed
  exact ⟨x,hx,fixed,fun y hy h => unique y ⟨hy,h⟩,a,koenigs (word φ w) x,
    a.analytic,a.injective,bd,a.value,a.local_chart.2,fun _ hz => a.intertwines hz,
    estimates (a.chart.preserves_family F bd)⟩

end CutOverlaps.DiskExamples
end

/-! Positive multipliers at every nonempty product and obstruction to simultaneous affine coordinates. -/

noncomputable section
open Set Metric Filter Topology Function RealMultipliers
open scoped Classical
namespace CutOverlaps.DiskExamples

open RealMultipliers.Example RealMultipliers.Example.Letter

theorem products_zero (w : List Letter) :
    word triple w 0 = 0 ∧ HasDerivAt (word triple w) ((1/3:ℂ)^w.length) 0 := by
  induction w with
  | nil =>
    simp only [word,List.length_nil,pow_zero]
    exact ⟨rfl,hasDerivAt_id _⟩
  | cons i w ih =>
    refine ⟨by rw [word,comp_apply,ih.1,fixes],?_⟩
    have outer : HasDerivAt (triple i) (1/3) (word triple w 0) := by
      rw [ih.1]
      exact ratio i
    have h := outer.comp 0 ih.2
    rw [word,List.length_cons,pow_succ']
    exact h

theorem product_embed (w : List Letter) (hw : w ≠ []) : Embeds disk (word triple w) := by
  induction w with
  | nil => contradiction
  | cons i w ih =>
    by_cases h : w = []
    · subst w
      exact embeds i
    exact (embeds i).comp (ih h)

theorem products_positive (w : List Letter) (hw : w ≠ []) :
    Attracting disk (word triple w) 0 ∧
    ∀ z ∈ disk, word triple w z = z →
      z = 0 ∧ deriv (word triple w) z = ((1/3:ℂ)^w.length) ∧
        0 < (deriv (word triple w) z).re ∧ (deriv (word triple w) z).im = 0 := by
  obtain ⟨zero,slope⟩ := products_zero w
  have f := product_embed w hw
  refine ⟨f.attracting disk_domain center zero,?_⟩
  intro z hz fixed
  have eq : z = 0 := (f.unique_fixed disk_domain).unique ⟨hz,fixed⟩ ⟨center,zero⟩
  subst z
  refine ⟨rfl,slope.deriv,?_⟩
  rw [slope.deriv,show (1/3:ℂ)^w.length = Complex.ofReal ((1/3:ℝ)^w.length) by push_cast; rfl,
    Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨by positivity,rfl⟩

/-- In a common affine coordinate all three maps would be affine contractions
with a shared centre. Thus two noncommuting generators suffice. -/
theorem no_affine : ¬ AffineCoordinate disk triple := by
  rintro ⟨h,_,inj,formula⟩
  obtain ⟨a,b,hR⟩ := formula R
  obtain ⟨c,d,hF⟩ := formula F
  have left := hR 0 center
  have right := hF 0 center
  rw [fixes] at left right
  let z := (1/2:ℂ)
  have hz : z ∈ disk := by norm_num [z]
  have eq : triple R (triple F z) = triple F (triple R z) := by
    apply inj ((embeds R).maps ((embeds F).maps hz)) ((embeds F).maps ((embeds R).maps hz))
    rw [hR _ ((embeds F).maps hz),hF _ ((embeds R).maps hz),hR z hz,hF z hz]
    linear_combination (c-1)*left + (1-a)*right
  norm_num [triple,coefficient,z] at eq

end CutOverlaps.DiskExamples
end

/-! A secant argument uses only continuity, without any differentiability assumption on the inverse curve parameter. -/

noncomputable section
open Set Metric Filter Topology Function RealMultipliers
open scoped Classical
namespace CutOverlaps.DiskExamples

open RealMultipliers.Example RealMultipliers.Example.Letter

variable {Γ : Set ℂ}

/-- A relatively closed regular curve preserved by positive scalar
contraction lies on its tangent line at the centre. -/
theorem tangent_line (reg : RegularCurve Γ) (sub : Γ ⊆ disk)
    (zero : 0 ∈ Γ) (step : MapsTo (triple R) Γ Γ) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ z ∈ Γ, (d / z).im = 0 := by
  obtain ⟨V,l,r,γ,ρ,openV,hV,_,smooth,nonzero,eq,cont,left⟩ := reg _ zero
  have image : (0:ℂ) ∈ γ '' Ioo l r := by rw [eq]; exact ⟨zero,hV⟩
  obtain ⟨t,ht,origin⟩ := image
  refine ⟨deriv γ t, nonzero t ht,?_⟩
  intro z hz
  by_cases nz : z = 0
  · rw [nz,div_zero,Complex.zero_im]
  let w (n : ℕ) := (triple R)^[n] z
  have limit : Tendsto w atTop (𝓝 0) :=
    ((embeds R).attracting disk_domain center (fixes R)).converges (sub hz)
  have nz' (n : ℕ) : w n ≠ 0 := by
    intro h
    have inj := (embeds R).inj.iterate (embeds R).maps n
    exact nz (inj (sub hz) center (h.trans ((show IsFixedPt (triple R) 0 from fixes R).iterate n).symm))
  have real (n : ℕ) : (w n / z).im = 0 := by
    induction n with
    | zero => change (z/z).im = _; rw [div_self nz,Complex.one_im]
    | succ n ih =>
      have e : w (n+1) = w n / 3 := by unfold w; rw [iterate_succ_apply',linear]
      rw [e,div_right_comm]
      simp [ih]
  have eventually : ∀ᶠ n in atTop, γ (ρ (w n)) = w n ∧ ρ (w n) ≠ t := by
    filter_upwards [limit.eventually (openV.eventually_mem hV)] with n hv
    have mem : w n ∈ γ '' Ioo l r := by rw [eq]; exact ⟨step.iterate n hz,hv⟩
    obtain ⟨s,hs,e⟩ := mem
    have inv : ρ (w n) = s := (congrArg ρ e.symm).trans (left hs)
    rw [inv]
    exact ⟨e,fun est => nz' n (e.symm.trans (by rw [est,origin]))⟩
  have parameter : Tendsto (ρ ∘ w) atTop (𝓝[≠] t) := by
    rw [tendsto_nhdsWithin_iff]
    have hρ := (cont.continuousAt (openV.mem_nhds hV)).tendsto.comp limit
    have at_zero : ρ 0 = t := (congrArg ρ origin.symm).trans (left ht)
    rw [at_zero] at hρ
    exact ⟨hρ,eventually.mono fun _ h => h.2⟩
  have result := ((smooth t ht).differentiableAt.hasDerivAt.tendsto_slope.comp parameter).div_const z
  apply tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp result)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually] with n good
  change 0 = (slope γ t (ρ (w n)) / z).im
  rw [slope_def_module, good.1,origin,sub_zero]
  change 0 = (((ρ (w n) - t)⁻¹ • w n) / z).im
  rw [Complex.real_smul,mul_div_assoc,
    Complex.mul_im,real,Complex.ofReal_im]
  ring

end CutOverlaps.DiskExamples
end

/-! The three-map obstruction with every product multiplier positive and neither a common affine coordinate nor an invariant curve. -/

noncomputable section
open Set Metric Filter Topology Function RealMultipliers
open scoped Classical
namespace CutOverlaps.DiskExamples

open RealMultipliers.Example RealMultipliers.Example.Letter

private theorem nontrivial {Γ : Set ℂ} (reg : RegularCurve Γ) (zero : 0 ∈ Γ) :
    ∃ z ∈ Γ, z ≠ 0 := by
  obtain ⟨V,l,r,γ,ρ,_,hV,_,_,_,eq,_,left⟩ := reg _ zero
  have image : (0:ℂ) ∈ γ '' Ioo l r := by rw [eq]; exact ⟨zero,hV⟩
  obtain ⟨t,ht,origin⟩ := image
  obtain ⟨s,gt,hr⟩ := exists_between ht.2
  have hs : s ∈ Ioo l r := ⟨ht.1.trans gt,hr⟩
  have mem : γ s ∈ Γ ∩ V := by rw [←eq]; exact mem_image_of_mem γ hs
  exact ⟨γ s,mem.1,fun h => gt.ne' (left.injOn hs ht (h.trans origin.symm))⟩

theorem no_curve : ¬ InvariantCurve disk (range triple) := by
  rintro ⟨Γ,live,sub,closed,reg,inv⟩
  have step (i : Letter) : MapsTo (triple i) Γ Γ := inv _ (mem_range_self i)
  have attr := (embeds R).attracting disk_domain center (fixes R)
  have zero := fixed_in_curve attr live sub closed (step R)
  obtain ⟨z,hz,nz⟩ := nontrivial reg zero
  obtain ⟨d,nd,real⟩ := tangent_line reg sub zero (step R)
  have collinear (i : Letter) : (triple i z / z).im = 0 := by
    have h := real _ (step i hz)
    have e : triple i z / z = (d / z) / (d / triple i z) := by
      rw [div_div_div_comm,div_self nd,one_div,inv_div]
    rw [e,Complex.div_im,real z hz,h]
    ring
  have re := collinear G
  have im := collinear F
  have ar : triple G z / z = 1/3 + Complex.I*z/12 := by
    rw [triple,coefficient]
    field_simp
  have ai : triple F z / z = 1/3 + z/12 := by
    rw [triple,coefficient]
    field_simp
  rw [ar] at re
  rw [ai] at im
  norm_num [Complex.div_im] at re im
  exact nz (Complex.ext (by simp; linarith only [re]) (by simp; linarith only [im]))

/-- The common-fixed-point example on the open unit disk, including uniform
injectivity, contraction and compact containment for each generator. -/
theorem example_on_disk :
    (∀ i, Embeds disk (triple i) ∧ IsCompact (closure (triple i '' disk)) ∧
      triple i 0 = 0 ∧ ∀ x ∈ disk, ∀ y ∈ disk,
        (1/6:ℝ)*dist x y ≤ dist (triple i x) (triple i y) ∧
          dist (triple i x) (triple i y) ≤ (1/2:ℝ)*dist x y) ∧
    (∀ w : List Letter, w ≠ [] → Attracting disk (word triple w) 0 ∧
      ∀ z ∈ disk, word triple w z = z →
        z = 0 ∧ deriv (word triple w) z = ((1/3:ℂ)^w.length) ∧
          0 < (deriv (word triple w) z).re ∧ (deriv (word triple w) z).im = 0) ∧
    ¬ AffineCoordinate disk triple ∧ ¬ InvariantCurve disk (range triple) :=
  ⟨fun i => ⟨embeds i,(embeds i).compact disk_domain,fixes i,fun _ hx _ hy => separation i hx hy⟩,
    products_positive,no_affine,no_curve⟩

end CutOverlaps.DiskExamples
end
