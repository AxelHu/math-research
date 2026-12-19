import ConditionalPowers.PlaneSlices
import ConditionalPowers.SchubertReadout

/-! Passage to projection and slicing of sets via approximating laws.
The approximants need not share a coding space or a family of rank tests. -/

noncomputable section
namespace ConditionalPowers.ProjectedSetTransfer
open MeasureTheory Set Filter Topology
open PlaneSlices SchubertReadout ProjectionExceptionalSet PositivePlaneImages
open scoped ENNReal

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] [StandardBorelSpace Z]
  {m k q : ℕ} {s : Set Z} {d t : ℝ}

/-- The projection data used from a single approximating law. The
original nonlinear measure theorem supplies these data in
`ProjectedSetInputs.witness`. -/
def Witness (m k q : ℕ) (s : Set Z) (d : ℝ) : Prop :=
  d ≤ ((q+k : ℕ) : ℝ) ∧
  ∃ (ρ : Measure Z) (_ : IsFiniteMeasure ρ) (T : Set Z),
    T ⊆ s ∧ MeasurableSet T ∧ 0 < ρ T ∧
    Covered k (k*(m-k)+k-⌈d⌉₊) (k*(m-k)-q) (OriginalPlaneSetPassage.Good ρ (d-k))

def projectsAndSlices (k : ℕ) (s : Set Z) (K : Submodule ℝ Z) : Prop :=
  0 < planeVolume K s ∧ height K s = dimH s-k

theorem Witness.single (h : Witness m k q s d) :
    Covered k (k*(m-k)+k-⌈d⌉₊) (k*(m-k)-q)
      (fun K => 0 < planeVolume K s ∧ ENNReal.ofReal (d-k) ≤ height K s) := by
  obtain ⟨_,ρ,hρ,T,hsub,hT,hpos,law⟩ := h
  exact weaken law le_rfl (fun _ _ hh => of_inner_mass hsub hT hpos hh)

private theorem limit_lower {a : ℝ≥0∞} {u : ℕ → ℝ}
    (ha : ∀ n : ℕ, t-1/((n : ℝ)+1) < u n)
    (hl : ∀ n, ENNReal.ofReal (u n-k) ≤ a) :
    ENNReal.ofReal t-k ≤ a := by
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_sub _ (by positivity)]
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have hbt : (b : ℝ) < t-k := lt_of_not_ge fun he => hb'.not_ge (by
    rw [ENNReal.coe_nnreal_eq]
    exact ENNReal.ofReal_le_ofReal he)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < t-k-b by linarith)
  apply hb.not_ge
  rw [ENNReal.coe_nnreal_eq]
  exact (ENNReal.ofReal_le_ofReal (show (b : ℝ) ≤ u n-k by linarith [ha n])).trans (hl n)

/-- The set assertion of the projection theorem under approximability.
Only a cofinal collection of dimensions below the target is used.
The same union of Schubert varieties and the same Borel remainder
serve the volume assertion and the full essential supremum. -/
theorem transfer (ht : (k : ℝ) < t) (hs : dimH s = ENNReal.ofReal t)
    (approx : ∀ a : ℝ, (k : ℝ) ≤ a → a < t → ∃ d, a < d ∧ Witness m k q s d) :
    t ≤ ((q+k : ℕ) : ℝ) ∧
    Covered k (k*(m-k)+k-⌈t⌉₊) (k*(m-k)-q) (projectsAndSlices k s) ∧
    dimH (exceptional k (projectsAndSlices k s)) ≤
      ((k*(m-k)+k-⌈t⌉₊ : ℕ) : ℝ≥0∞) := by
  classical
  have hceil : (⌈t⌉₊ : ℝ)-1 < t := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ t by linarith [Nat.cast_nonneg (α:=ℝ) k])]
  let a (n : ℕ) := max (max (k : ℝ) ((⌈t⌉₊ : ℝ)-1)) (t-1/((n : ℝ)+1))
  have hlo (n : ℕ) : (k : ℝ) ≤ a n := le_max_of_le_left (le_max_left ..)
  have hhi (n : ℕ) : a n < t :=
    max_lt (max_lt ht hceil) (sub_lt_self _ (by positivity))
  choose u hu hw using fun n => approx (a n) (hlo n) (hhi n)
  have hround (n : ℕ) : ⌈t⌉₊ ≤ ⌈u n⌉₊ := by
    have hprev : (⌈t⌉₊ : ℝ)-1 < u n :=
      lt_of_le_of_lt (le_max_of_le_left (le_max_right ..)) (hu n)
    have hcast : (⌈t⌉₊ : ℝ) < (⌈u n⌉₊ : ℝ)+1 := by linarith [Nat.le_ceil (u n)]
    exact Nat.le_of_lt_succ (by exact_mod_cast hcast)
  have hbound : ⌈t⌉₊ ≤ q+k := (hround 0).trans (Nat.ceil_le.mpr (hw 0).1)
  let P (n : ℕ) (K : Submodule ℝ Z) :=
    0 < planeVolume K s ∧ ENNReal.ofReal (u n-k) ≤ height K s
  have hcov (n : ℕ) : Covered k (k*(m-k)+k-⌈t⌉₊) (k*(m-k)-q) (P n) :=
    weaken (hw n).single (Nat.sub_le_sub_left (hround n) _) (fun _ _ h => h)
  have hfinal : Covered k (k*(m-k)+k-⌈t⌉₊) (k*(m-k)-q) (projectsAndSlices k s) := by
    apply weaken (OriginalCountablePlanes.all P hcov) le_rfl
    intro K hK hall
    refine ⟨(hall 0).1,le_antisymm (height_le s hK) ?_⟩
    rw [hs]
    exact limit_lower (u:=u) (fun n => lt_of_le_of_lt (le_max_right ..) (hu n))
      (fun n => (hall n).2)
  exact ⟨Nat.ceil_le.mp hbound,hfinal,bound hfinal (by omega)⟩

/-- A convergent sequence of dimensions suffices. Terms of dimension
at most k need no projection result. -/
theorem of_sequence (ht : (k : ℝ) < t) (hs : dimH s = ENNReal.ofReal t)
    {u : ℕ → ℝ} (lim : Tendsto u atTop (𝓝 t))
    (approx : ∀ n, (k : ℝ) < u n → Witness m k q s (u n)) :
    t ≤ ((q+k : ℕ) : ℝ) ∧
    Covered k (k*(m-k)+k-⌈t⌉₊) (k*(m-k)-q) (projectsAndSlices k s) ∧
    dimH (exceptional k (projectsAndSlices k s)) ≤
      ((k*(m-k)+k-⌈t⌉₊ : ℕ) : ℝ≥0∞) := by
  apply transfer ht hs
  intro a hka hat
  obtain ⟨n,hn⟩ := (lim.eventually_const_lt hat).exists
  exact ⟨u n,hn,approx n (hka.trans_lt hn)⟩

end ConditionalPowers.ProjectedSetTransfer
