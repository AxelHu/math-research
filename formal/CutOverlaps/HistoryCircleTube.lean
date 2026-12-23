import CutOverlaps.HistoryDirectMarkers

/-! The compact test set may be nonconvex. Local strict
differentiability on a thickening gives a uniform Lipschitz bound
there for each of finitely many jets. -/

noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CutOverlaps.History.Circle
open Direct

variable {I : Set ℂ} {s d D k n : ℕ} {C : Fin s → MarkerChart I}
    {r M h ε L : ℝ}

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {Ψ : ℂ × P → ℂ} {p q : P} {x y : ℂ}

def tube (I : Set ℂ) (P : Type*) [NormedAddCommGroup P] (r : ℝ) :=
  cthickening r (I ×ˢ ({0} : Set P))

omit [NormedSpace ℂ P] in
theorem nearby (hx : x ∈ I) (hy : ‖y-x‖ ≤ r) (hp : ‖p‖ ≤ r) :
    (y,p) ∈ tube I P r := by
  refine mem_cthickening_of_dist_le _ (x,0) _ _ ⟨hx,rfl⟩ ?_
  change max (dist y x) (dist p 0) ≤ r
  rw [dist_eq_norm y,dist_zero_right]
  exact max_le hy hp

omit [NormedSpace ℂ P] in
theorem inside (hx : x ∈ I) (hp : ‖p‖ ≤ r) : (x,p) ∈ tube I P r :=
  nearby hx (by simpa using (norm_nonneg p).trans hp) hp

structure Regular (I : Set ℂ) (Ψ : ℂ × P → ℂ) (n : ℕ) (r M : ℝ) : Prop where
  pos : 0 < r
  large : 1 ≤ M
  hol : AnalyticOnNhd ℂ Ψ (tube I P r)
  lip : ∀ j ≤ n, ∀ z ∈ tube I P r, ∀ y ∈ tube I P r,
    ‖directJet j Ψ y - directJet j Ψ z‖ ≤ M * ‖y-z‖

theorem regular [ProperSpace P] (compact : IsCompact I) (n : ℕ)
    (h : ∀ x ∈ I, AnalyticAt ℂ Ψ (x,0)) :
    ∃ r M : ℝ, Regular I Ψ n r M := by
  have c : IsCompact (I ×ˢ ({0} : Set P)) := compact.prod isCompact_singleton
  obtain ⟨r,pr,sub⟩ := c.exists_cthickening_subset_open (isOpen_analyticAt ℂ Ψ)
    (by rintro ⟨x,p⟩ ⟨hx,hp⟩; change p = 0 at hp; subst p; exact h x hx)
  have hc : IsCompact (tube I P r) := c.cthickening
  have localLip (j : Fin (n+1)) : LocallyLipschitzOn (tube I P r) (directJet j Ψ) := by
    intro z hz
    obtain ⟨K,U,hu,lip⟩ :=
      (directJet_analyticAt (sub hz) j).hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨K,U,mem_nhdsWithin_of_mem_nhds hu,lip⟩
  choose B lip using fun j => (localLip j).exists_lipschitzOnWith_of_compact hc
  obtain ⟨M,big⟩ := (finite_range (fun j => (B j : ℝ))).bddAbove
  refine ⟨r,max 1 M,pr,le_max_left _ _,fun _ hz => sub hz,?_⟩
  intro j hj z hz y hy
  let a : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  have e := (lip a).dist_le_mul _ hy _ hz
  rw [dist_eq_norm,dist_eq_norm] at e
  exact e.trans (mul_le_mul_of_nonneg_right
    ((big (mem_range_self a)).trans (le_max_right _ _)) (norm_nonneg _))


end CutOverlaps.History.Circle
