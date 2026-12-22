import CutOverlaps.HistoryApprox

/-! The polynomial trials are chosen on the entire compact guard L.
Only their velocity estimates are restricted to the small upper disk.
This distinction preserves uniform smallness of all primitive letters,
including on the real interval. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.History

variable {ι : Type*} {Ω D L J K : Set ℂ} {φ : ι → ℂ → ℂ}
    {f A : ℂ → ℂ} {X : ℝ → ℂ → ℂ} {a b c : ℂ} {t ε η C r T τ : ℝ} {n : ℕ}

structure Surface (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (D L : Set ℂ) : Prop where
  ambient : IsOpen Ω
  inner : IsOpen D
  guard : D ⊆ L
  compact : IsCompact L
  outer : L ⊆ Ω
  generators : ∀ i, MapsTo (φ i) Ω Ω
  injective : ∀ i, InjOn (φ i) Ω
  invariant : ∀ i, MapsTo (φ i) D D

def disk (t : ℝ) := closedBall (upper t) (t/4)
def arena (t : ℝ) := closedBall (upper t) (t/8)

theorem upper_tube (ht : 0 < t) (hk : K ⊆ arena t) (sub : disk t ⊆ Ω)
    (a b c : ℂ) : ∃ C, FlowTube Ω K (disk t) (quadratic a b c) (t/8) C := by
  have hol := quadratic_analytic a b c (disk t)
  have hc : IsCompact (disk t) := isCompact_closedBall _ _
  obtain ⟨M,bound⟩ := hc.exists_bound_of_continuousOn hol.continuousOn
  obtain ⟨N,slope⟩ := hc.exists_bound_of_continuousOn hol.deriv.continuousOn
  have small : K ⊆ disk t := hk.trans (closedBall_subset_closedBall (by linarith))
  let C := max 1 (max M N)
  have h : max M N ≤ C := le_max_right _ _
  refine ⟨C,hc,small,sub,by positivity,le_max_left _ _,
    fun x hx => (bound x (small hx)).trans ((le_max_left _ _).trans h),?_⟩
  intro x hx y hy
  have hy' : y ∈ disk t := by
    rw [disk,mem_closedBall]
    rw [←dist_eq_norm] at hy
    linarith only [hy,mem_closedBall.mp (hk hx),dist_triangle y x (upper t)]
  refine ⟨hy',?_⟩
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hol u hu).differentiableAt)
    (fun u hu => (slope u hu).trans ((le_max_right _ _).trans h))
    (small hx) hy'

theorem Surface.upper_step (ctx : Surface Ω φ D L)
    (all : AllTraces Ω φ) (ht : 0 < t) (hd : disk t ⊆ D) (hη : 0 < η) (a b c : ℂ) :
    ∃ v : ℝ, 0 < v ∧ ∀ τ : ℝ, 0 < τ → τ ≤ v → ∃ A,
      Side Ω φ (disk t) η τ (quadratic a b c) A ∧ Trace Ω φ L (η/2) A := by
  obtain ⟨P,close⟩ := upper_polynomial ht (half_pos hη) a b c
  obtain ⟨v,hv,trial⟩ := (all P).synchronize ctx.ambient ctx.compact ctx.outer (half_pos hη)
  refine ⟨v,hv,?_⟩
  intro τ hτ hτ'
  obtain ⟨A,B,h⟩ := trial τ hτ hτ'
  refine ⟨A,?_,h.up.trace⟩
  apply (h.up.mono hτ.le (hd.trans ctx.guard) le_rfl).convert hτ (half_le_self hη.le)
  intro z hz
  exact (close z hz).trans (by linarith)

end CutOverlaps.History
