import ExposureLength.SeparationCost

/-! The same faces are used for both tests. The two conditions
differ only in whether a small positive value is required to
come from a nearby supporting form with an actual contact. -/

noncomputable section
namespace TangentChains.Difference

open Reduction Sections Length ChainOptima.Positive
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C X : Set E} {h g q : E →ₗ[ℝ] ℝ} {r m : ℕ}
    {F : ι → E →ₗ[ℝ] ℝ} {R : E → ℝ}

def terminal (K X : Set E) (g : E →ₗ[ℝ] ℝ) (r : ℕ) :=
  layers X r (cut K g)

def normals (K C : Set E) :=
  {f : E →ₗ[ℝ] ℝ | f ∈ DualPos K ∧ ∀ z ∈ C, f z = 0}

def ratio (X : Set E) (g h : E →ₗ[ℝ] ℝ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → ∃ z ∈ X, 0 < g z ∧ c * g z < h z

def nearby [FiniteDimensional ℝ E] (X : Set E) (g : E →ₗ[ℝ] ℝ)
    (N : Set (E →ₗ[ℝ] ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q ∈ N, ‖LinearMap.toContinuousLinearMap (q-g)‖ < ε ∧
    ∃ z ∈ X, q z = 0 ∧ 0 < g z

def RatioTest (K : Set E) (r : ℕ) : Prop :=
  ∃ g ∈ DualPos K, ∃ X ⊆ K, Region X ∧ IsClosed X ∧
    ∃ h ∈ normals K (terminal K X g r), ratio X g h

def ContactTest [FiniteDimensional ℝ E] (K : Set E) (r : ℕ) : Prop :=
  ∃ g ∈ DualPos K, ∃ X ⊆ K, Region X ∧ IsClosed X ∧
    nearby X g (normals K (terminal K X g r))

def subcone (K : Set E) (L : ι → E →ₗ[ℝ] ℝ) : Set E :=
  {z | z ∈ K ∧ ∀ i, L i z ≤ 0}

theorem subcone_region (hc : ConeHyp K) (F : ι → E →ₗ[ℝ] ℝ) :
    Region (subcone K F) := by
  refine ⟨⟨hc.zero,fun i => (map_zero (F i)).le⟩,?_,?_⟩
  · rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨hc.add hx hy,fun i => by rw [map_add]; exact add_nonpos (hx' i) (hy' i)⟩
  rintro t x ht ⟨hx,hx'⟩
  refine ⟨hc.scale ht hx,fun i => ?_⟩
  rw [map_smul,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos ht (hx' i)

theorem subcone_closed [FiniteDimensional ℝ E] (hc : ConeHyp K)
    (F : ι → E →ₗ[ℝ] ℝ) : IsClosed (subcone K F) := by
  change IsClosed (K ∩ {z | ∀ i, F i z ≤ 0})
  rw [Set.setOf_forall]
  exact hc.closed.inter (isClosed_iInter fun i =>
    isClosed_le (F i).continuous_of_finiteDimensional continuous_const)

theorem normal_zeros (K : Set E) (R : E → ℝ) :
    normals K (zeros K R) = DualFace K R := by
  ext f
  exact ⟨fun h z hz => ⟨h.1 _ hz,fun he => h.2 _ ⟨hz,he⟩⟩,
    fun h => ⟨fun _ hz => (h _ hz).1,fun _ hz => (h _ hz.1).2 hz.2⟩⟩

end TangentChains.Difference
