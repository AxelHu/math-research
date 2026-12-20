import TangentChains.ContactReduction

/-! Adjoin one supporting form to columns obtained on its kernel.
The new column need not belong to the cone. -/

noncomputable section
namespace TangentChains.Reduction

open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {F : ι → E →ₗ[ℝ] ℝ}
    {g h : E →ₗ[ℝ] ℝ} {z : ι → E}

def adjoin (g : E →ₗ[ℝ] ℝ) (F : ι → E →ₗ[ℝ] ℝ) : Option ι → E →ₗ[ℝ] ℝ
  | none => g
  | some i => F i

def sectionPos (K : Set E) (g h : E →ₗ[ℝ] ℝ) :=
  {x | x ∈ K ∧ 0 < h x ∧ g x = 0}

theorem section_operations (hc : ConeHyp K) (g h : E →ₗ[ℝ] ℝ) :
    PositiveOperations (sectionPos K g h) := by
  have hpos := positive_operations hc h
  constructor
  · rintro x y ⟨hx,hx',he⟩ ⟨hy,hy',he'⟩ t ht
    obtain ⟨ha,hb⟩ := hpos.move ⟨hx,hx'⟩ ⟨hy,hy'⟩ ht
    exact ⟨ha,hb,by rw [map_add,map_smul,he,he',smul_zero,zero_add]⟩
  rintro x ⟨hx,hx',he⟩ t ht
  obtain ⟨ha,hb⟩ := hpos.scale ⟨hx,hx'⟩ ht
  exact ⟨ha,hb,by rw [map_smul,he,smul_zero]⟩

variable [Fintype ι]

theorem extra_column (he : Columns F z) (hz : ∀ i, g (z i) = 0)
    (hg : ∃ x, 0 < g x) :
    ∃ y : E, Columns (adjoin g F) (fun i => Option.elim i y z) := by
  obtain ⟨x,hx⟩ := hg
  let v := (g x)⁻¹ • x
  let w := ∑ i, F i v • z i
  have hv : g v = 1 := by unfold v; rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hx.ne']
  have hw : g w = 0 := by simp [w,map_sum,hz]
  refine ⟨v-w,?_⟩
  intro i j
  cases i with
  | none =>
    cases j with
    | none => simp [adjoin,hv,hw]
    | some j =>
      have he' : F j w = F j v := he.eval (fun l => F l v) j
      simp [adjoin,he']
  | some i =>
    cases j with
    | none => simp [adjoin,hz]
    | some j =>
      have hh := he i j
      by_cases hij : i = j <;> simpa [adjoin,hij] using hh

theorem adjoin_rank [FiniteDimensional ℝ E] (he : Columns F z)
    (hz : ∀ i, z i ∈ sectionPos K g h) (hg : ∃ x ∈ K, 0 < g x)
    (hh : h ∈ DualFace K R) (hg' : g ∈ DualFace K R)
    (hu : UnboundedRatio K R h) (h0 : ∀ p ∈ zeros K R, ∀ i, F i p = 0)
    (hle : ∀ p ∈ K, g p ≤ R p) (hf : ∀ p ∈ K, ∀ i, F i p ≤ R p) :
    Fintype.card ι + 1 + Module.finrank ℝ (Submodule.span ℝ (zeros K R)) <
      Module.finrank ℝ E := by
  obtain ⟨x,_,hx⟩ := hg
  obtain ⟨y,hy⟩ := extra_column he (g := g) (fun i => (hz i).2.2) ⟨x,hx⟩
  rw [← Fintype.card_option]
  refine hy.rank hu (fun p hp => (hh p hp.1).2 hp.2) ?_ ?_
  · intro p hp i
    cases i with
    | none => exact (hg' p hp.1).2 hp.2
    | some i => exact h0 p hp i
  intro p hp i
  cases i with
  | none =>
    change g p * h y ≤ |h y| * R p
    rw [mul_comm]
    exact mul_le_mul (le_abs_self _) (hle p hp) (hg' p hp).1 (abs_nonneg _)
  | some i =>
    change F i p * h (z i) ≤ |h (z i)| * R p
    rw [abs_of_pos (hz i).2.1,mul_comm]
    exact mul_le_mul_of_nonneg_left (hf p hp i) (hz i).2.1.le

end TangentChains.Reduction
