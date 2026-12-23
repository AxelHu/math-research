import CutOverlaps.HistoryBridgeInverse

/-! Uniform real derivatives for the comparison map. Only the
ratio of the two original scales, not a lower bound for either
of them, enters the bound. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Scaled
open Jet

variable {n d D : ℕ} {x y z R r K B M a b c h t η : ℝ} {F G H : ℝ → ℝ}

structure Solution (F G H : ℝ → ℝ) (r R M : ℝ) (n : ℕ) : Prop where
  hol : AnalyticOnNhd ℝ H (disk r)
  into : MapsTo H (disk r) (disk R)
  value : ∀ x ∈ disk r, G (H x) = F x
  bd : ∀ x ∈ disk r, Bound H x (n+1) M

theorem comparison (p : 0 < R) (k : 1 ≤ K) (b : 1 ≤ B) (n : ℕ) :
    ∃ r M : ℝ, 0 < r ∧ r ≤ R ∧ 1 ≤ M ∧ ∀ {F G : ℝ → ℝ},
      Shape F R K n → Shape G R K n → size F ≤ B * size G →
      |F 0-G 0| ≤ r * size G → ∃ H, Solution F G H r R M n := by
  obtain ⟨r,pr,small,room⟩ := radius_choice p k b
  obtain ⟨M,big,solve⟩ := Jet.solve (one_le_mul_of_one_le_of_one_le k b) (n+1)
  refine ⟨r,M,pr,small,big,?_⟩
  intro F G f g comp close
  let H := inverse G R ∘ F
  have sub : disk r ⊆ disk R := Icc_subset_Icc (neg_le_neg small) small
  have good (x) (hx : x ∈ disk r) := g.branch (near f g comp close small room hx)
  have hol : AnalyticOnNhd ℝ H (disk r) :=
    fun x hx => (good x hx).2.2.comp (f.hol x (sub hx))
  refine ⟨H,hol,fun _ hx => (good _ hx).1,fun _ hx => (good _ hx).2.1,?_⟩
  intro x hx
  have h := (good x hx).1
  have germ : G ∘ H =ᶠ[𝓝 x] F := by
    have cont : ContinuousAt (fun y => K * |F y - G 0|) x :=
      continuousAt_const.mul ((f.hol _ (sub hx)).continuousAt.sub continuousAt_const).abs
    filter_upwards [cont.eventually (gt_mem_nhds (near f g comp close small room hx))]
      with y hy
    exact (g.branch hy).2.1
  have up : K ≤ K*B := le_mul_of_one_le_right f.kpos.le b
  refine solve H G x (size G) g.live (g.hol _ h) (hol x hx)
    ((g.low _ h).trans (mul_le_mul_of_nonneg_right up (abs_nonneg _)))
    ((g.bd _ h).mono le_rfl (mul_le_mul_of_nonneg_right up g.live.le)) ?_
  intro j hj le
  rw [germ.iteratedDeriv_eq j,mul_assoc]
  exact (f.bd x (sub hx) j hj le).trans (mul_le_mul_of_nonneg_left comp f.kpos.le)

theorem invert (g : Shape G R K n) (sol : Solution F G H r R M n)
    (hx : x ∈ disk r) (hy : y ∈ disk R) (near : |F x - G y| ≤ η * size G) :
    |H x - y| ≤ K * η := by
  apply le_of_mul_le_mul_left _ g.live
  refine (g.sec (sol.into hx) hy).2.trans ?_
  rw [sol.value _ hx]
  exact (mul_le_mul_of_nonneg_left near g.kpos.le).trans_eq (by ring)

end CutOverlaps.History.Scaled
