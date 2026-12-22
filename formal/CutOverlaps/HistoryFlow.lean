import CutOverlaps.HistoryTube

/-! Track compact families of paths for arbitrary complex quadratics in
the upper arena, preserving the complete original guard. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.History

variable {ι : Type*} {Ω D L J K : Set ℂ} {φ : ι → ℂ → ℂ}
    {f A : ℂ → ℂ} {X : ℝ → ℂ → ℂ} {a b c : ℂ} {t ε η C r T τ : ℝ} {n : ℕ}

theorem schedule_reach (h : Schedule Ω φ K (disk t) f A r C η T τ ε)
    (trace : Trace Ω φ L (η/2) A) (paths : Paths f J K T X)
    (hk : K ⊆ arena t) (hd : disk t ⊆ D) (sub : D ⊆ L) (hε : ε ≤ t/8)
    (final : n * τ = T) :
    ∃ w, SmallList Ω φ L ε w ∧ (∀ x ∈ J, Keeps D w x) ∧
      ∀ x ∈ J, dist (run w x) (X T x) < ε := by
  obtain ⟨w,rfl,letters,prefixes⟩ := trace
  have pos := h.tolerance
  have small := h.small
  have close (x : ℂ) (hx : x ∈ J) (s : ℝ) (hs : s ∈ Set.Icc 0 T)
      (z : ℂ) (near : dist z (X s x) ≤ ε) : z ∈ D := by
    apply hd
    rw [disk,mem_closedBall]
    linarith only [hε,near,dist_triangle z (X s x) (upper t),
      mem_closedBall.mp (hk (paths.inside x hx s hs))]
  refine ⟨copies w n,(SmallList.mono letters (by linarith)).copies n,?_,?_⟩
  · intro x hx
    have init : x ∈ D :=
      close _ hx 0 ⟨le_rfl,paths.time.le⟩ _ (by rw [paths.start x hx,dist_self]; linarith)
    apply Keeps.copies init
    intro m hm u v eq
    have time := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm.le) h.time.le).trans_eq final
    have hu := h.control paths hx time
    have he := (prefixes u v eq).2 _ (sub (hd hu.1))
    apply close x hx (m*τ) ⟨mul_nonneg (Nat.cast_nonneg _) h.time.le,time⟩
    refine (dist_triangle _ ((run w)^[m] x) _).trans ?_
    rw [dist_eq_norm,dist_eq_norm]
    linarith only [he,hu.2,small,pos]
  · intro x hx
    have near := (h.control paths hx final.le).2
    rw [final] at near
    rw [run_copies,dist_eq_norm]
    linarith only [near,pos,small]

theorem Surface.upper_flow (ctx : Surface Ω φ D L) (all : AllTraces Ω φ)
    (ht : 0 < t) (hd : disk t ⊆ D) (hk : K ⊆ arena t)
    (paths : Paths (quadratic a b c) J K T X) : Reach Ω φ D L J (X T) := by
  intro δ hδ
  let ε := min δ (t/8)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨C,tube⟩ := upper_tube ht hk ((hd.trans ctx.guard).trans ctx.outer) a b c
  have hC := tube.positive
  let r := t/8
  have hr : 0 < r := by unfold r; positivity
  let η := min (ε/2) (min r (ε/2) / (2 * Real.exp (C*T)))
  have hη : 0 < η := by unfold η; positivity
  have total : 2 * η * Real.exp (C*T) ≤ min r (ε/2) := by
    rw [mul_comm 2,mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨v,hv,step⟩ := ctx.upper_step all ht hd hη a b c
  obtain ⟨n,τ,_,hτ,τsmall,final⟩ := time_mesh paths.time
    (show 0 < min v (min (r/C) (η/C/C)) by positivity)
  obtain ⟨A,side,trace⟩ := step τ hτ (τsmall.trans (min_le_left _ _))
  obtain ⟨inside,error⟩ := le_min_iff.mp (τsmall.trans (min_le_right _ _))
  have sched : Schedule Ω φ K (disk t) (quadratic a b c) A r C η T τ ε :=
    ⟨tube,side,hτ,hη,(le_div_iff₀' hC).mp inside,
      (le_div_iff₀' hC).mp ((le_div_iff₀' hC).mp error),min_le_left _ _,total⟩
  obtain ⟨w,letters,keeps,reads⟩ := schedule_reach sched trace paths hk hd ctx.guard
    (min_le_right _ _) final
  exact ⟨w,letters.mono (min_le_left _ _),keeps,
    fun x hx => (reads x hx).trans_le (min_le_left _ _)⟩

end CutOverlaps.History
