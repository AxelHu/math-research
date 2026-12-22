import CutOverlaps.HistoryPlaneIdentity

/-! A single pair and a single trailing word work for all outer
words. Its logarithmic ratio is a small Lipschitz perturbation of
a fixed nonzero complex multiple of the trailing word. -/
noncomputable section
open Set Filter Topology Metric MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Plane
open Components TestGeometry

variable {A : Type*} {f : A → ℂ → ℂ} {Δ K : Set ℂ}
    {F G H : ℂ → ℂ} {o z μ x y : ℂ} {m n l k : ℕ}

variable [Nonempty A]

structure Reading (L : Bool → Word A l) (q : Step.Planar f K) : Prop where
  distinct : L false ≠ L true
  analytic : ∀ {m} (W : Word A m), AnalyticOnNhd ℂ (q.signal W) K
  bounded : ∃ B : ℝ, ∀ {m} (W : Word A m), ∀ z ∈ K, ‖q.signal W z‖ ≤ B
  exp : ∀ {m} (W : Word A m), ∀ z ∈ K, Complex.exp (q.signal W z) =
    deriv (product f (Fin.append W (L false))) z /
      deriv (product f (Fin.append W (L true))) z

def Relative (q : Step.Planar f K) (T : Word A k) (a : ℂ) (θ : ℝ) :=
  ∀ {m} (W : Word A m), ∀ x ∈ K, ∀ y ∈ K,
    ‖q.signal W x - q.signal W y - (product f T x - product f T y)*a‖ ≤
      θ * ‖a‖ * dist (product f T x) (product f T y)

theorem sum_error {u v a b a' b' z : ℂ} {D : ℝ}
    (main : ‖u-v-z‖ ≤ D/2) (one : dist a a' ≤ D/4) (two : dist b b' ≤ D/4) :
    ‖u+(a-b) - (v+(a'-b')) - z‖ ≤ D := by
  rw [dist_eq_norm] at one two
  rw [show u+(a-b) - (v+(a'-b')) - z = (u-v-z)+((a-a')-(b-b')) by ring]
  exact (norm_add_le _ _).trans ((add_le_add main
    ((norm_sub_le _ _).trans (add_le_add one two))).trans_eq (by ring))

theorem Reference.choose (c : Reference f K Δ) (na : ¬ HolomorphicOverlaps.AffineIn Δ f)
    {θ : ℝ} (pos : 0 < θ) :
    ∃ l, ∃ L : Bool → Word A l, ∃ q : Step.Planar f K, Reading L q ∧
      ∃ k, ∃ T : Word A k, ∃ a : ℂ, a ≠ 0 ∧ Relative q T a θ := by
  obtain ⟨j,ne,s,V,hit⟩ := c.focus_word na
  let p := product f V c.o
  have hp : p ∈ Δ := c.sub (Curve.forward c.d V c.mem)
  obtain ⟨an,nonzero⟩ := c.main_regular j hp hit
  let a := deriv (c.main j p) p
  have pa : 0 < ‖a‖ := norm_pos_iff.mpr nonzero
  have price := mul_pos pos pa
  obtain ⟨U,hu,localAn,linear⟩ := linear_window an (half_pos price)
  obtain ⟨k,T,into⟩ := c.aim V hu
  obtain ⟨n,B,_,small⟩ := c.small_residue (div_pos price (show (0:ℝ) < 4 by norm_num))
  have tail := Curve.forward c.d T
  have tel := (c.word_analytic T).mono c.sub
  have head := localAn.comp tel into
  refine ⟨_,c.choice j n T,c.observed p n j T,
    ⟨c.distinct ne n T,?_,?_,fun W _ hz => c.observed_exp n j W T hp hz⟩,k,T,a,nonzero,?_⟩
  · intro m W
    exact head.add ((((small W j).1).comp tel tail).sub (((small W c.i).1).comp tel tail))
  · obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp
      (c.d.compact.image_of_continuousOn head.continuousOn).isBounded
    refine ⟨C+(B+B),?_⟩
    intro m W z hz
    have one := (small W j).2.1 _ (tail hz)
    have two := (small W c.i).2.1 _ (tail hz)
    exact (norm_add_le _ _).trans (add_le_add (hC _ (mem_image_of_mem _ hz))
      ((norm_sub_le _ _).trans (add_le_add one two)))
  intro m W x hx y hy
  apply sum_error
  · rw [← div_mul_eq_mul_div]
    exact linear _ (into hx) _ (into hy)
  · rw [← div_mul_eq_mul_div]
    exact (small W j).2.2 _ (tail hx) _ (tail hy)
  rw [← div_mul_eq_mul_div]
  exact (small W c.i).2.2 _ (tail hx) _ (tail hy)

end CutOverlaps.History.Plane
