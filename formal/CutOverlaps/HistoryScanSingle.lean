import CutOverlaps.HistoryScanProfile

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}


variable [Fintype A] (p : Normal F K D I V i r)
    {Z : ℕ → Type} (q : ℕ → Pack A) (n : ℕ → ℕ) (L : ∀ j, (q j).R → Z j)

/-- The geometrical part is entirely finite in the row length. The
upper bound on the row length is independent of the packet sizes. -/
def Rows (w : ℕ → ℕ) (C : ℕ) (τ : ℝ) : Prop :=
  ∃ (A B : ℕ) (ε : ℝ), 1 ≤ B ∧ 0 < ε ∧
    (∀ᶠ i in atTop, w i ≤ A*n i) ∧
    ∀ᶠ l : ℕ in atTop, ∃ c : ℕ, ∀ᶠ i in atTop,
      Reliable (q i) p l (c*n i) (l*w i) (τ*l*n i) ∧
      (Balanced (q i) p B (w i) l (ε*l*n i) →
        Efficient (q i) p l (C*l*n i) (l*w i) (τ*l*n i))

theorem single {δf δr τ : ℝ} {C : ℕ} (pt : 0 < τ) (pn : Tendsto n atTop atTop)
    (ft : ∀ c : ℕ, ∀ᶠ i in atTop,
      LowCost (q i) φ I (L i) (c*n i) ((δf+τ)*n i))
    (rt : ∀ l : ℕ, 0 < l → ∀ᶠ i in atTop, Reverse (q i) φ I (L i) l (C*l*n i) ((δr+τ)*l*n i))
    {w : ℕ → ℕ} (geom : Rows p q n w C τ) :
    ∃ r : ℕ, ∀ᶠ i in atTop, ∀ v : ℕ, r*n i ≤ v →
      FromLeft (q i) p (L i) v ≤ (δf + δr + 5*τ)*n i := by
  obtain ⟨A,B,ε,pB,pe,cap,rows⟩ := geom
  obtain ⟨m,hm⟩ := eventually_atTop.1 rows
  obtain ⟨J,select⟩ := balanced_row p (a := A) (m := m+1) pB (by omega) pe
  have good : ∀ᶠ i in atTop, ∀ l ∈ Finset.Icc (m+1) J,
      Balanced (q i) p B (w i) l (ε*l*n i) →
      l * (FromLeft (q i) p (L i) (l*w i) - 6) ≤
        τ*l*n i + l*((δf+τ)*n i) + (δr+τ)*l*n i + τ*l*n i := by
    apply (eventually_all_finset _).mpr
    intro l hl
    have h := (Finset.mem_Icc.mp hl).1
    obtain ⟨c,cover⟩ := hm l (by omega)
    filter_upwards [cover,ft c,rt l (by omega)] with i hi forward' reverse' bal
    exact transfer (q i) p forward' reverse' hi.1 (hi.2 bal)
  obtain ⟨M,hM⟩ := exists_nat_gt (6/τ)
  refine ⟨J*A,?_⟩
  filter_upwards [cap,good,pn.eventually (eventually_ge_atTop (M+1))] with i hi paid big
  intro v hv
  obtain ⟨l,lo,up,bal⟩ := select (q i) (n i) (w i) (by omega) hi
  have le := paid l (Finset.mem_Icc.mpr ⟨lo,up⟩) bal
  have scale : l*w i ≤ v := (Nat.mul_le_mul up hi).trans
    ((Nat.mul_assoc J A (n i)).symm.le.trans hv)
  have tiny : 6 ≤ τ*n i := by
    rw [mul_comm]
    exact (div_le_iff₀ pt).mp (hM.le.trans (by exact_mod_cast (show M ≤ n i by omega)))
  refine (cheaper (q i) p (L i) scale).trans ?_
  have pl : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  apply le_of_mul_le_mul_left _ pl
  linarith only [le,mul_le_mul_of_nonneg_left tiny pl.le]

end CutOverlaps.History.Sets.Scan
