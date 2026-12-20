import ExposureLength.Radial

/-! A strict exposure chain and the cost of a missing face.
The correction is one precisely when the radial cone already
meets that face outside the lineality space. -/

noncomputable section
namespace TangentChains.Length

open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B C G K : Set E} {p : E} {n m : ℕ} {g : E →ₗ[ℝ] ℝ}

def cut (G : Set E) (g : E →ₗ[ℝ] ℝ) := G ∩ {p | g p = 0}

def Exposes (A B : Set E) : Prop :=
  ∃ g ∈ DualPos A, B = cut A g ∧ ∃ p ∈ A, 0 < g p

inductive Steps : Set E → Set E → ℕ → Prop
  | stop (G : Set E) : Steps G G 0
  | next {A B C : Set E} {n : ℕ} : Exposes A B → Steps B C n → Steps A C (n+1)

def extra (K : Set E) (p : E) (G : Set E) : ℕ :=
  if radial K p ∩ G ⊆ axis (tangent K p) then 0 else 1

def DefectAt (K : Set E) (p : E) (m : ℕ) : Prop :=
  ∃ (G : Set E) (n : ℕ), Steps (tangent K p) G n ∧
    ¬G ⊆ axis (tangent K p) ∧ ¬G ⊆ closure (radial K p ∩ G) ∧ n + extra K p G ≤ m

def Defect (K : Set E) (m : ℕ) : Prop :=
  ∃ p ∈ K, p ≠ 0 ∧ DefectAt K p m

theorem cut_region (hg : Region G) (g : E →ₗ[ℝ] ℝ) : Region (cut G g) := by
  refine ⟨⟨hg.zero,map_zero g⟩,?_,?_⟩
  · rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨hg.add hx hy,by change g (x+y) = 0; rw [map_add,hx',hy',add_zero]⟩
  rintro t x ht ⟨hx,hx'⟩
  exact ⟨hg.scale ht hx,by change g (t • x) = 0; rw [map_smul,hx',smul_zero]⟩

theorem cut_closed [FiniteDimensional ℝ E] (hg : IsClosed G) (g : E →ₗ[ℝ] ℝ) :
    IsClosed (cut G g) :=
  hg.inter (isClosed_eq g.continuous_of_finiteDimensional continuous_const)

theorem cut_axis (hg : g ∈ DualPos G) (hp : p ∈ axis G) : p ∈ axis (cut G g) :=
  ⟨⟨hp.1,zero_axis hg hp⟩,⟨hp.2,show g (-p) = 0 by rw [map_neg,zero_axis hg hp,neg_zero]⟩⟩

theorem Steps.subset (hs : Steps A B n) : B ⊆ A := by
  induction hs with
  | stop => exact Set.Subset.refl _
  | next h _ ih =>
    obtain ⟨g,_,rfl,_⟩ := h
    exact fun _ hp => (ih hp).1

theorem Steps.inherit (hs : Steps A B n) (ha : Region A) (hp : p ∈ axis A) :
    Region B ∧ p ∈ axis B := by
  induction hs with
  | stop => exact ⟨ha,hp⟩
  | next h _ ih =>
    obtain ⟨g,hg,rfl,_⟩ := h
    exact ih (cut_region ha g) (cut_axis hg hp)

theorem Steps.closed [FiniteDimensional ℝ E] (hs : Steps A B n) (ha : IsClosed A) :
    IsClosed B := by
  induction hs with
  | stop => exact ha
  | next h _ ih =>
    obtain ⟨g,_,rfl,_⟩ := h
    exact ih (cut_closed ha g)

end TangentChains.Length
