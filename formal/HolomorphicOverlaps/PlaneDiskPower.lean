import HolomorphicOverlaps.PlaneUniform

/-!
# Compact propagation of the disk estimate

The integer annulus argument and the connected-domain extension are
adapted from the auxiliary WalkAnnulus and WalkReach proofs. Neither
of these unpublished modules is required as a dependency.
-/

noncomputable section
namespace HolomorphicOverlaps.Propagation
open Set Metric Filter
open scoped Topology

structure UnitBound (Ω : Set ℂ) (f : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f Ω
  bound : ∀ z ∈ Ω, ‖f z‖ ≤ 1

variable {Ω : Set ℂ} {f : ℂ → ℂ} {r R : ℝ} {c z : ℂ}

lemma UnitBound.annulus (hf : UnitBound Ω f) (hR : 0 < R) (hr : 0 < r)
    (hΩ : closedBall c R ⊆ Ω) (k : ℕ)
    (h : ∀ w ∈ closedBall c r, ‖f w‖ ≤ (r/R)^k)
    (hz : r < dist z c) (hz' : dist z c < R) : ‖f z‖ ≤ (dist z c / R)^k := by
  let A := ball c R ∩ (closedBall c r)ᶜ
  let u := fun w : ℂ => f w / (w - c)^k
  have hsub : closure A ⊆ closedBall c R ∩ {w | r ≤ dist w c} := by
    refine closure_minimal ?_ (isClosed_closedBall.inter
      (isClosed_le continuous_const (continuous_id.dist continuous_const)))
    intro w hw
    exact ⟨ball_subset_closedBall hw.1, (lt_of_not_ge (fun he => hw.2 (mem_closedBall.mpr he))).le⟩
  have hp (w : ℂ) (hw : w ∈ closure A) : 0 < dist w c := hr.trans_le (hsub hw).2
  have hd : DifferentiableOn ℂ u (closure A) := by
    refine DifferentiableOn.div (hf.diff.mono fun w hw => hΩ (hsub hw).1)
      ((differentiableOn_id.sub_const c).pow k) ?_
    intro w hw
    exact pow_ne_zero _ (sub_ne_zero.mpr (dist_pos.mp (hp w hw)))
  have he (w : ℂ) (hw : w ∈ closure A) :
      ‖u w‖ ≤ (R^k)⁻¹ ↔ ‖f w‖ ≤ (dist w c / R)^k := by
    rw [show u w = f w / (w - c)^k from rfl, norm_div, norm_pow, ← dist_eq_norm, div_pow,
      div_le_iff₀ (pow_pos (hp w hw) k), mul_comm, div_eq_mul_inv]
  have hb : ∀ w ∈ frontier A, ‖u w‖ ≤ (R^k)⁻¹ := by
    intro w hw
    rw [he w (frontier_subset_closure hw)]
    rcases frontier_inter_subset (ball c R) (closedBall c r)ᶜ hw with h₁ | h₂
    · have ht := h₁.1
      rw [frontier_ball _ hR.ne', mem_sphere] at ht
      rw [ht, div_self hR.ne', one_pow]
      exact hf.bound w (hΩ (mem_closedBall.mpr ht.le))
    · have ht := h₂.2
      rw [frontier_compl, frontier_closedBall _ hr.ne', mem_sphere] at ht
      rw [ht]
      exact h w (mem_closedBall.mpr ht.le)
  have hm : z ∈ closure A := subset_closure
    ⟨mem_ball.mpr hz', fun h₁ => hz.not_ge (mem_closedBall.mp h₁)⟩
  have hbd : Bornology.IsBounded A := isBounded_ball.subset inter_subset_left
  exact (he z hm).mp
    (Complex.norm_le_of_forall_mem_frontier_norm_le hbd hd.diffContOnCl hb hm)

theorem UnitBound.expand (hf : UnitBound Ω f) (hR : 0 < R) (hr : 0 < r)
    (hΩ : closedBall c R ⊆ Ω) {m : ℕ} (hm : 1 ≤ m) (hs : (1/2 : ℝ)^m ≤ r/R)
    (k : ℕ) (h : ∀ w ∈ closedBall c r, ‖f w‖ ≤ (1/2 : ℝ)^(m*k)) (hz : dist z c ≤ R/2) :
    ‖f z‖ ≤ (1/2 : ℝ)^k := by
  by_cases hi : dist z c ≤ r
  · exact (h z (mem_closedBall.mpr hi)).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_left k hm))
  have hb : ∀ w ∈ closedBall c r, ‖f w‖ ≤ (r/R)^k := by
    intro w hw
    refine (h w hw).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hs k
  refine (hf.annulus hR hr hΩ k hb (lt_of_not_ge hi) (by linarith)).trans ?_
  exact pow_le_pow_left₀ (div_nonneg dist_nonneg hR.le)
    ((div_le_iff₀ hR).mpr (by linarith)) _

def Reach (Ω A U : Set ℂ) (N : ℕ) : Prop :=
  ∀ (f : ℂ → ℂ), UnitBound Ω f → ∀ k : ℕ,
    (∀ x ∈ A, ‖f x‖ ≤ (1/2 : ℝ)^(N*k)) → ∀ y ∈ U, ‖f y‖ ≤ (1/2 : ℝ)^k

def accessible (Ω A : Set ℂ) : Set ℂ :=
  {z | ∃ (U : Set ℂ) (N : ℕ), IsOpen U ∧ z ∈ U ∧ Reach Ω A U N}

variable {Ω A U K : Set ℂ} {N M : ℕ}

lemma Reach.mono (h : Reach Ω A U N) (hm : N ≤ M) : Reach Ω A U M := by
  intro f hf k hk
  exact h f hf k (fun x hx => (hk x hx).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_right k hm)))

lemma accessible_open (Ω A : Set ℂ) : IsOpen (accessible Ω A) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro z ⟨U, N, ho, hz, hu⟩
  exact ⟨U, fun w hw => ⟨U, N, ho, hw, hu⟩, ho, hz⟩

lemma accessible_closed (ho : IsOpen Ω) {x : ℂ} (hx : x ∈ Ω)
    (ha : x ∈ closure (accessible Ω A)) : x ∈ accessible Ω A := by
  obtain ⟨R, hR, hΩ⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  obtain ⟨y, ⟨U, N, hu, hy, hreach⟩, hxy⟩ :=
    Metric.mem_closure_iff.mp ha (R/8) (by positivity)
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds hy)
  have hs : 0 < R/2 := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hr hs) (by norm_num : (1/2 : ℝ) < 1)
  have hm' : (1/2 : ℝ)^(m+1) ≤ r/(R/2) :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)).trans hm.le
  have hsub : closedBall y (R/2) ⊆ Ω := by
    intro z hz
    apply hΩ
    rw [mem_closedBall] at hz ⊢
    linarith [dist_triangle_right z x y]
  refine ⟨ball y (R/4), N*(m+1), isOpen_ball, mem_ball.mpr (by linarith), ?_⟩
  intro f hf k hk z hz
  rw [Nat.mul_assoc] at hk
  refine hf.expand hs hr hsub (Nat.succ_pos m) hm' k
    (fun w hw => hreach f hf ((m+1)*k) hk w (hrU hw)) ?_
  linarith [mem_ball.mp hz]

lemma accessible_all (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    (ha : (Ω ∩ interior A).Nonempty) : Ω ⊆ accessible Ω A := by
  have hu := accessible_open Ω A
  have hd : Disjoint (accessible Ω A) (closure (accessible Ω A))ᶜ :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => h₂ (subset_closure h₁)
  refine hc.subset_left_of_subset_union hu isClosed_closure.isOpen_compl hd ?_ ?_
  · intro x hx
    by_cases h : x ∈ closure (accessible Ω A)
    · exact Or.inl (accessible_closed ho hx h)
    exact Or.inr h
  obtain ⟨x, hx, hA⟩ := ha
  refine ⟨x, hx, interior A, 1, isOpen_interior, hA, ?_⟩
  intro f hf k hk z hz
  rw [one_mul] at hk
  exact hk z (interior_subset hz)

theorem compact_reach (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    (ha : (Ω ∩ interior A).Nonempty) (hk : IsCompact K) (hs : K ⊆ Ω) :
    ∃ N : ℕ, 0 < N ∧ Reach Ω A K N := by
  have he : ∃ N : ℕ, Reach Ω A K N := by
    refine hk.induction_on (p := fun L => ∃ N, Reach Ω A L N) ?_ ?_ ?_ ?_
    · exact ⟨0, fun _ _ _ _ _ h => h.elim⟩
    · rintro s t h ⟨N, hN⟩
      exact ⟨N, fun f hf k hk z hz => hN f hf k hk z (h hz)⟩
    · rintro s t ⟨m, hm⟩ ⟨n, hn⟩
      refine ⟨max m n, ?_⟩
      intro f hf k hh z hz
      rcases hz with hz | hz
      · exact (hm.mono (le_max_left _ _)) f hf k hh z hz
      exact (hn.mono (le_max_right _ _)) f hf k hh z hz
    intro x hx
    obtain ⟨U, N, hU, hu, hr⟩ := accessible_all ho hc ha (hs hx)
    exact ⟨U, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hu), N, hr⟩
  obtain ⟨N, hN⟩ := he
  exact ⟨N+1, Nat.succ_pos _, hN.mono (Nat.le_succ _)⟩

end HolomorphicOverlaps.Propagation
