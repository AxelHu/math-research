import MovingExceptions.TubeCover

/-! Combining the tube covering with adaptive weighted incidence.
The exceptional set of letters at a step is allowed to depend on
the entire subspace selected by the history. -/
noncomputable section
namespace MovingExceptions.Strips

open Module MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} {n : ℕ} {S : ι → Set E} {B p r : ℝ}

def Pivot (S : Set E) (B p r : ℝ) (J : Submodule ℝ E) : Prop :=
  ∃ (f : E →L[ℝ] ℝ) (c : ℝ) (v : E),
    ‖f‖ ≤ B ∧ (∀ x ∈ S, |f x - c| ≤ r) ∧ v ∈ J ∧ ‖v‖ ≤ 1 ∧ p ≤ |f v|

def Good (S : ι → Set E) (B p r : ℝ) (n : ℕ) (u : Fin n → ι) : Prop :=
  ∃ (R : Fin n → E →L[ℝ] ℝ) (c : Fin n → ℝ), Separated R p ∧
    (∀ i, ‖R i‖ ≤ B) ∧ (∀ i, ∀ x ∈ S (u i), |R i x - c i| ≤ r)

theorem good_step {R : Fin n → E →L[ℝ] ℝ} {c : Fin n → ℝ} {u : Fin n → ι}
    (h : Separated R p) (hf : ∀ i, ‖R i‖ ≤ B)
    (hx : ∀ i, ∀ x ∈ S (u i), |R i x - c i| ≤ r) {j : ι}
    (hj : Pivot (S j) B p r (Rows R).ker) :
    Good S B p r (n+1) (Fin.snoc u j) := by
  obtain ⟨f,b,v,hb,hs,hk,hv,hl⟩ := hj
  have hz : ∀ i, R i v = 0 := fun i => congrFun (LinearMap.mem_ker.mp hk) i
  refine ⟨Fin.snoc R f,Fin.snoc c b,h.snoc hv hz hl,?_,?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simpa using hb
    | cast i => simpa using hf i
  · intro i
    induction i using Fin.lastCases with
    | last => simpa using hs
    | cast i => simpa using hx i

theorem miss_anti {P Q : Prop} (h : P → Q) : miss Q ≤ miss P := by
  by_cases hp : P
  · simp [miss,hp,h hp]
  simpa [miss,hp] using miss_le_one Q

variable [Fintype ι] [FiniteDimensional ℝ E] [MeasurableSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {m d : ℕ} {a t δ ε : ℝ}

/-- A single-subspace estimate for the letters and a flatness estimate
for the parameter law imply the moment bound. In particular, there
is no assumption about the mass of any joint incidence. -/
theorem incidence (hd : 0 < d) (hμ : μ.real Set.univ ≤ 1)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1)
    (hS : ∀ i, MeasurableSet (S i)) (ha : 0 ≤ a) (thick : ∀ i, a ≤ μ.real (S i))
    (hp : 0 < p) (ht : 0 < t) (hb : 0 ≤ B)
    (hm : d * (B*t + r) < (m:ℝ) * (p*t)) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hflat : Flat μ d t δ)
    (bad : ∀ n < d, ∀ J : Submodule ℝ E, finrank ℝ J = finrank ℝ E - n →
      ∑ i, w i * miss (Pivot (S i) B p r J) ≤ ε) :
    (a * ∑ i, w i)^d ≤ (m:ℝ)^d * δ + d * ε := by
  apply adaptive_incidence hμ hd w hw hs S hS ha (by positivity) hε thick (Good S B p r)
  · intro u
    exact ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  · rintro n hn u ⟨R,c,h,hf,hx⟩
    refine le_trans ?_ (bad n hn _ (h.dim hp))
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (miss_anti (good_step h hf hx)) (hw i)
  · rintro u ⟨R,c,h,hf,hx⟩
    exact mass hflat hd R c h hp ht hb hf hm fun x hxs i => hx i x (Set.mem_iInter.mp hxs i)

end MovingExceptions.Strips
