import MovingExceptions.TubeNet

/-! Interpolation for the final intersection and a multiplicative
update. The first disjunct allows an arbitrarily small supply of
letters with no available row at all. -/
noncomputable section
namespace MovingExceptions.Strips
open MeasureTheory Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
  {B r s t δ β z y : ℝ} {T S : Set E}

def PartialCover (T : Set E) (n : ℕ) (s δ β z : ℝ) : Prop :=
  1 ≤ z ∧ (1 ≤ δ^β * z ∨
    ∃ (R : Fin n → E →L[ℝ] ℝ) (V : Finset (Fin n → ℝ)) (q : ℝ),
      0 < q ∧ Separated R q ∧ Net R V (n*s) T ∧ (V.card:ℝ)^β ≤ z)

def StepBound (S : Set E) (J : Submodule ℝ E) (B r t s δ β y : ℝ) : Prop :=
  1 ≤ y ∧ (1 ≤ δ^β * y ∨
    ∃ (m : ℕ) (p : ℝ), 0 < p ∧ B*t+r < (m:ℝ)*(p*s) ∧
      Pivot S B p r J ∧ (m:ℝ)^β ≤ y)

theorem initial (T : Set E) (s δ β : ℝ) : PartialCover T 0 s δ β 1 := by
  classical
  refine ⟨le_rfl,Or.inr ⟨Fin.elim0,{0},1,one_pos,fun i => Fin.elim0 i,?_,by simp⟩⟩
  intro x _
  exact ⟨x,Finset.mem_singleton.mpr (funext fun i => Fin.elim0 i),by simp⟩

theorem update {R : Fin n → E →L[ℝ] ℝ} {V : Finset (Fin n → ℝ)} {q : ℝ}
    (hz : 1 ≤ z) (hq : 0 < q) (h : Separated R q) (hV : Net R V (n*s) T)
    (hcost : (V.card:ℝ)^β ≤ z)
    (hs : 0 < s) (ht : (n:ℝ)*s ≤ t) (hβ : 0 ≤ β)
    (he : StepBound S (Rows R).ker B r t s δ β y) :
    PartialCover (T ∩ S) (n+1) s δ β (z*y) := by
  obtain ⟨hy,he⟩ := he
  refine ⟨one_le_mul_of_one_le_of_one_le hz hy,?_⟩
  rcases he with he | ⟨m,p,hp,hm,hpiv,hmy⟩
  · left
    rw [mul_comm z,← mul_assoc]
    exact one_le_mul_of_one_le_of_one_le he hz
  obtain ⟨A,W,hA,hcard,hW⟩ := grow h hV hs ht hp hm hpiv
  refine Or.inr ⟨A,W,min q p,lt_min hq hp,hA,hW,?_⟩
  calc
    _ ≤ ((V.card:ℝ)*m)^β :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hcard) hβ
    _ ≤ _ := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      exact mul_le_mul hcost hmy (by positivity) (zero_le_one.trans hz)

theorem finish [FiniteDimensional ℝ E] [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    (hu : μ.real Set.univ ≤ 1) (hflat : Flat μ n (n*s) δ)
    (hδ : 0 ≤ δ) (hβ : 0 ≤ β) (hβ' : β ≤ 1) (h : PartialCover T n s δ β z) :
    μ.real T ≤ δ^β * z := by
  have h1 : μ.real T ≤ 1 := (measureReal_mono (Set.subset_univ T)).trans hu
  rcases h.2 with hz | ⟨R,V,p,hp,hR,hV,hcost⟩
  · exact h1.trans hz
  calc
    _ ≤ (μ.real T)^β := Real.self_le_rpow_of_le_one measureReal_nonneg h1 hβ'
    _ ≤ (δ*V.card)^β := Real.rpow_le_rpow measureReal_nonneg (charge hflat hp hR hV) hβ
    _ ≤ _ := by
      rw [Real.mul_rpow hδ (by positivity)]
      exact mul_le_mul_of_nonneg_left hcost (by positivity)

end MovingExceptions.Strips
