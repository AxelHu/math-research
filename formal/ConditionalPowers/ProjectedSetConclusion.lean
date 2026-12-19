import ConditionalPowers.ProjectedSetInputs

/-! The essential supremum on the actual projected set, with intrinsic
volume in the target plane. -/
noncomputable section
namespace ConditionalPowers.ProjectedSetConclusion
open MeasureTheory Set Filter Topology
open scoped ENNReal
open ProjectionExceptionalSet SchubertReadout ProjectedSetTransfer ProjectedSetInputs

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z]

def onImage {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [mY : MeasurableSpace Y] [bY : BorelSpace Y]
    (k : ℕ) (S : Set Z) (P : Z →L[ℝ] Y) : Prop :=
  0 < volume (P '' S) ∧
  essSup (fun y => dimH {z ∈ S | P z = y}) (volume.restrict (P '' S)) = dimH S-k

def conclusion (k : ℕ) (S : Set Z) (K : Submodule ℝ Z) : Prop :=
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  onImage (mY:=borel K) (bY:=⟨rfl⟩) k S K.orthogonalProjection

/-- Fibre dimension vanishes away from the projected set. No
measurability of that set is required for this restriction identity. -/
theorem restrict_to_image {k : ℕ} {S : Set Z} {K : Submodule ℝ Z}
    (h : projectsAndSlices k S K) : conclusion k S K := by
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  refine ⟨h.1,?_⟩
  apply Eq.trans _ h.2
  apply ENNReal.essSup_restrict_eq_of_support_subset
  intro y hy
  by_contra hmiss
  have he : {z ∈ S | K.orthogonalProjection z = y} = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun z hz => hmiss ⟨z,hz.1,hz.2⟩
  apply hy
  change dimH {z ∈ S | K.orthogonalProjection z = y} = 0
  rw [he,dimH_empty]

variable [MeasurableSpace Z] [BorelSpace Z]
  [HasBesicovitchCovering Z] [StandardBorelSpace Z]
  {k m q : ℕ} {S : Set Z} {t : ℝ}

/-- Theorem 1.1(2) from the approximating models. The exceptional set
for the joint assertion has both the rounded dimension bound and the
countable Schubert decomposition with smaller Borel remainder. -/
theorem set_projections (hk : 0 < k) (hkt : (k : ℝ) < t) (hs : dimH S = ENNReal.ofReal t)
    (basis : Module.Basis (Fin m) ℝ Z) (frostman : ChartFrostman m k q)
    {u : ℕ → ℝ} (lim : Tendsto u atTop (𝓝 t))
    (models : ∀ n, (k : ℝ) < u n → Nonempty (Input k q S (u n))) :
    t ≤ ((q+k : ℕ) : ℝ) ∧
    Covered k (k*(m-k)+k-⌈t⌉₊) (k*(m-k)-q) (conclusion k S) ∧
    dimH (exceptional k (conclusion k S)) ≤
      ((k*(m-k)+k-⌈t⌉₊ : ℕ) : ℝ≥0∞) := by
  obtain ⟨ht,h,_⟩ := projections hk hkt hs basis frostman lim models
  have h' : Covered k (k*(m-k)+k-⌈t⌉₊) (k*(m-k)-q) (conclusion k S) :=
    weaken h le_rfl (fun _ _ hK => restrict_to_image hK)
  have hceil : ⌈t⌉₊ ≤ q+k := Nat.ceil_le.mpr ht
  exact ⟨ht,h',bound h' (by omega)⟩

end ConditionalPowers.ProjectedSetConclusion
