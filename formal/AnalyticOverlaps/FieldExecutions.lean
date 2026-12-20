import AnalyticOverlaps.FieldExecute

/-!
# Simultaneous execution of a finite family with one common length
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {ι β : Type*} {φ : ι → ℂ → ℂ} {Ω D L : Set ℂ}

theorem synchronized_execution [Finite β] {J : β → Set ℂ} {T ε : β → ℝ}
    {X : β → ℝ → ℂ → ℂ}
    (h : ∀ b, Executable Ω φ D L (J b) (T b) (X b) (ε b)) :
    ∃ (N : β → ℕ) (t : β → ℝ) (w : β → List (ℂ → ℂ)),
      (∀ b, Tracking D (J b) (T b) (X b) (ε b) (N b) (t b) (w b)) ∧
      ∀ᶠ m : ℕ in atTop, ∃ c : β → Encoding ι, ∀ b,
        (c b).Valid Ω φ L (ε b) m (w b) ∧
        Executed D φ (J b) (c b) (w b) (N b) := by
  unfold Executable at h
  choose N t w hw using h
  refine ⟨N, t, w, fun b => (hw b).1, ?_⟩
  filter_upwards [eventually_all.mpr (fun b => (hw b).2)] with m hm
  exact Classical.axiomOfChoice hm

def PolynomialExecutions (Ω : Set ℂ) (φ : ι → ℂ → ℂ) : Prop :=
  ∀ (D L : Set ℂ), IsOpen D → D ⊆ L → IsCompact L → L ⊆ Ω →
    (∀ i, MapsTo (φ i) D D) →
    ∀ (P : Polynomial ℝ) (c : ℝ) (J K : Set ℂ) (T : ℝ) (X : ℝ → ℂ → ℂ),
      IsCompact K → K ⊆ D → Paths (c • fun z => P.eval₂ (algebraMap ℝ ℂ) z) J K T X →
      ∀ ε : ℝ, 0 < ε → Executable Ω φ D L J T X ε

lemma AllTraces.executions (h : AllTraces Ω φ) (ho : IsOpen Ω)
    (hφ : ∀ i, Branch Ω (φ i)) (hi : ∀ i, InjOn (φ i) Ω) (i : ι) :
    PolynomialExecutions Ω φ :=
  fun _ _ hd hdL hL hLΩ hm P c _ _ _ _ hc hk hp _ he =>
    ((h P).scale c).execute ho hc hk hp hd hdL hL hLΩ hφ hi hm i he

variable [Finite ι] {p q : ℕ → List ι} {e : ℕ → ℝ} {J : Set ℂ} {κ a C : ℝ} {i : ι}

theorem FastOn.executions (h : FastOn φ p q J C e)
    (hconv : Convex ℝ J) (hzero : (0 : ℂ) ∈ J) (hne : ∃ b ∈ J, b ≠ (0 : ℂ)) (hJ : J ⊆ Ω)
    (ho : IsOpen Ω) (hc : IsPreconnected Ω) (hbd : Bornology.IsBounded Ω)
    (hφ : ∀ i, Branch Ω (φ i)) (hκ : 0 < κ) (hl : ∀ i, LowerOn Ω (φ i) κ)
    (hlin : ∀ z ∈ Ω, φ i z = (a : ℂ) * z)
    (ha : 0 < |a|) (ha' : |a| < 1) (hm : ¬ ∀ j, φ j 0 = 0) :
    (∀ j, ProjectiveOn Ω (φ j)) ∨ PolynomialExecutions Ω φ := by
  apply (h.convex_alternative hconv hzero hne hJ ho hc hbd hφ hκ hl hlin ha ha' hm).imp_right
  exact fun h => h.1.executions ho hφ (fun j => (hl j).injOn hκ) i

end AnalyticOverlaps.Field
