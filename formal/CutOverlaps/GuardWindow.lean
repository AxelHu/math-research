import CutOverlaps.GuardDerivative

/-! The geometric test is indexed by a single proposal and
a radius, independently of the report partition. The competing
word may choose its own witnessing site. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Guarded
open Components Angles Phase Cells Decision TestGeometry Anchor

variable {A 𝕜 K : Type*} [RCLike 𝕜] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype K] {g : A → 𝕜 → 𝕜} {I J : Set 𝕜}
    {r : RegularSystem g I J} (s : Presentation r.inner K) [CompactSpace I]
    (d : Distortion.Data g I) (p : Process A)

variable {n m L : ℕ} {l a b γ β : ℝ} {z : I} {P : Cells (Path A)}

def suffix (A : Type*) [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (l : ℝ) (n : ℕ) :=
  Grid.moved (words A (Signal.linearLevel l n)) (n-Signal.linearLevel l n)

def Tests (r : RegularSystem g I J) (z : I) (p : Process A)
    (L : ℕ) (l a b γ β : ℝ)
    (q : Signal.Copies p.law (words A n) (Fin m))
    (O : Fin m → Cells (Path A)) : Prop :=
  ∀ h : ℝ, period (L*n) < h → h ≤ tolerance (b*n) →
    ∀ x ∈ kept g z a n, ∃ E : Fin m → Set (Path A),
      (∀ i, ∃ me : MeasurableSet (E i), (O i).refines (flag (E i) me) ∧
        β * p.law.real ((words A n).atPoint x) ≤
          (q.site i).real ((words A n).atPoint x ∩ E i)) ∧
      ∀ y ∈ (suffix A l n).atPoint x,
        h*tolerance (γ*n)/4 ≤ dist (multiply r.inner n y) (multiply r.inner n x) →
        dist (multiply r.inner n y) (multiply r.inner n x) ≤ h →
        ∃ i, (q.site i).real ((words A n).atPoint y ∩ E i) ≤
          tolerance (γ*n)*p.law.real ((words A n).atPoint y)

omit [Nonempty A] in
theorem stages {q : Signal.Copies p.law (words A n) (Fin m)}
    {O : Fin m → Cells (Path A)}
    (test : Tests r z p L l a b γ β q O) (cap : β ≤ 1)
    (term : Terminal l n P) (guard : P.refines (literal g z a n)) :
    q.Stages O P (multiply r.inner n) (tolerance (b*n)) (period (L*n))
      (tolerance (γ*n)) β (tolerance (γ*n)) := by
  intro R _ finer h lower upper close x
  by_cases hx : x ∈ kept g z a n
  · obtain ⟨E,yes,no⟩ := test h lower upper x hx
    exact ⟨E,yes,fun y hy far => no y (term x (finer x hy)) far (close x y hy)⟩
  refine ⟨fun _ => univ,?_,?_⟩
  · intro i
    refine ⟨MeasurableSet.univ,?_,?_⟩
    · exact fun w y _ => by simp [flag]
    rw [inter_univ,measureReal_def,measureReal_def,q.same i _
      ((words A n).finite.mem_toFinset.mpr (mem_range_self _))]
    exact mul_le_of_le_one_left ENNReal.toReal_nonneg cap
  intro y hy far
  have eq := emergency_bad _ hx (guard x (finer x hy))
  rw [multiply_depends r.inner n eq,dist_self] at far
  exact (not_le_of_gt (div_pos (mul_pos ((period_pos _).trans lower)
    (tolerance_pos _)) (by norm_num : (0:ℝ) < 4)) far).elim

end CutOverlaps.Guarded
