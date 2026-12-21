import CutOverlaps.ContinuousSecant

/-! Uniform bounds for a compact invariant set of an analytic
injection. Uniform contraction follows from strict contraction on
distinct pairs and the strict derivative bound on the diagonal. -/

noncomputable section
open Set Filter Topology
namespace CutOverlaps.Distortion

variable {𝕜 : Type*} [RCLike 𝕜] {f : 𝕜 → 𝕜} {x y : 𝕜} {K : Set 𝕜}

theorem step_near (hf : AnalyticAt 𝕜 f x) (hg : AnalyticAt 𝕜 f y)
    (lo : 0 < ‖dslope f x y‖) (hi : ‖dslope f x y‖ < 1) :
    ∃ C ρ : ℝ, 1 ≤ C ∧ ρ ∈ Ioo (0:ℝ) 1 ∧
      ∀ᶠ z : 𝕜 × 𝕜 in 𝓝 (x,y), Step f z.1 z.2 C ρ := by
  obtain ⟨D,_,err⟩ := nearby_error hf hg
  obtain ⟨ρ,gap,small⟩ := exists_between hi
  let C := max 1 (max D (2/‖dslope f x y‖))
  have big : 2/‖dslope f x y‖ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have le : D ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have live : 1 < C * ‖sec f (x,y)‖ :=
    (by norm_num : (1:ℝ) < 2).trans_le ((div_le_iff₀ lo).mp big)
  have up : ‖sec f (x,y)‖ < ρ := gap
  have c := (continuous_sec hf hg).norm
  refine ⟨C,ρ,le_max_left _ _,⟨lo.trans gap,small⟩,?_⟩
  filter_upwards [err,(continuousAt_const.mul c).eventually (lt_mem_nhds live),
    c.eventually (gt_mem_nhds up)] with z a b d
  exact ⟨b.le,d.le,a.1.trans (mul_le_mul_of_nonneg_right le dist_nonneg),
    a.2.trans (mul_le_mul_of_nonneg_right le dist_nonneg)⟩

theorem uniform_secant (compact : IsCompact K) (hf : AnalyticOnNhd 𝕜 f K)
    (der : ∀ x ∈ K, 0 < ‖deriv f x‖ ∧ ‖deriv f x‖ < 1)
    (inj : InjOn f K) (strict : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist (f x) (f y) < dist x y) :
    ∃ C ρ : ℝ, 1 ≤ C ∧ ρ ∈ Ioo (0:ℝ) 1 ∧ ∀ x ∈ K, ∀ y ∈ K, Step f x y C ρ := by
  let cost (S : Set (𝕜 × 𝕜)) := ∃ C ρ : ℝ, 1 ≤ C ∧ ρ ∈ Ioo (0:ℝ) 1 ∧
    ∀ z ∈ S, Step f z.1 z.2 C ρ
  suffices cost (K ×ˢ K) by
    obtain ⟨C,ρ,pos,lt,bound⟩ := this
    exact ⟨C,ρ,pos,lt,fun x hx y hy => bound (x,y) ⟨hx,hy⟩⟩
  apply (compact.prod compact).induction_on (p := cost)
  · exact ⟨1,1/2,le_rfl,by norm_num [Set.mem_Ioo],fun _ h => h.elim⟩
  · rintro _ _ sub ⟨C,ρ,pos,lt,bound⟩
    exact ⟨C,ρ,pos,lt,fun z h => bound z (sub h)⟩
  · rintro _ _ ⟨C,ρ,pos,lt,bound⟩ ⟨D,σ,lo,hi,more⟩
    refine ⟨max C D,max ρ σ,pos.trans (le_max_left _ _),
      ⟨lt.1.trans_le (le_max_left _ _),max_lt lt.2 hi.2⟩,?_⟩
    rintro z (h|h)
    · exact (bound z h).mono (le_max_left _ _) (le_max_left _ _)
    exact (more z h).mono (le_max_right _ _) (le_max_right _ _)
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  have b : 0 < ‖dslope f x y‖ ∧ ‖dslope f x y‖ < 1 := by
    rcases eq_or_ne y x with rfl|ne
    · rw [dslope_same]
      exact der _ hx
    have pos := dist_pos.mpr ne
    have p := dist_pos.mpr (show f y ≠ f x from fun e => ne (inj hy hx e))
    have q := strict y hy x hx ne
    rw [←distance] at p q
    constructor
    · exact pos_of_mul_pos_right p pos.le
    exact lt_of_mul_lt_mul_left (by rwa [mul_one]) pos.le
  obtain ⟨C,ρ,pos,lt,near⟩ := step_near (hf x hx) (hf y hy) b.1 b.2
  exact ⟨_,mem_nhdsWithin_of_mem_nhds near,C,ρ,pos,lt,fun _ h => h⟩

end CutOverlaps.Distortion
