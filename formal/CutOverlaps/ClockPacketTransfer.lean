import CutOverlaps.ClockPacketProfile

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

variable {K : Set unitInterval} {V : ℕ → Type}
    (q : ℕ → Source K) (n : ℕ → ℕ) (L : ∀ i, (q i).A → V i)

/-- The geometrical part is entirely finite in the row length. The
upper bound on the row length is independent of the packet sizes. -/
def Rows (w : ℕ → ℕ) (C : ℕ) (τ : ℝ) : Prop :=
  ∃ (A B : ℕ) (ε : ℝ), 1 ≤ B ∧ 0 < ε ∧
    (∀ᶠ i in atTop, w i ≤ A*n i) ∧
    ∀ᶠ l : ℕ in atTop, ∃ c : ℕ, ∀ᶠ i in atTop,
      Reliable (q i) l (c*n i) (l*w i) (τ*l*n i) ∧
      (Balanced (q i) B (w i) l (ε*l*n i) →
        Efficient (q i) l (C*l*n i) (l*w i) (τ*l*n i))

theorem single {δf δr τ : ℝ} {C : ℕ} (pt : 0 < τ) (pn : Tendsto n atTop atTop)
    (ft : ∀ c : ℕ, ∀ᶠ i in atTop,
      LowCost (q i) (L i) (c*n i) ((δf+τ)*n i))
    (rt : ∀ l : ℕ, 0 < l → ∀ᶠ i in atTop, ∀ R : Word (q i).A l → ℕ,
      report (q i) R (C*l*n i) → FromRight (q i) (L i) R ((δr+τ)*l*n i))
    {w : ℕ → ℕ} (geom : Rows q n w C τ) :
    ∃ r : ℕ, ∀ᶠ i in atTop, ∀ v : ℕ, r*n i ≤ v →
      FromLeft (q i) (L i) v ≤ (δf + δr + 5*τ)*n i := by
  obtain ⟨A,B,ε,pB,pe,cap,rows⟩ := geom
  obtain ⟨m,hm⟩ := eventually_atTop.1 rows
  obtain ⟨J,select⟩ := balanced_row (A := A) (m := m+1) pB (by omega) pe
  have good : ∀ᶠ i in atTop, ∀ l ∈ Finset.Icc (m+1) J,
      Balanced (q i) B (w i) l (ε*l*n i) →
      l * (FromLeft (q i) (L i) (l*w i) - three) ≤
        τ*l*n i + l*((δf+τ)*n i) + (δr+τ)*l*n i + τ*l*n i := by
    apply (eventually_all_finset _).mpr
    intro l hl
    have h := (Finset.mem_Icc.mp hl).1
    obtain ⟨c,cover⟩ := hm l (by omega)
    filter_upwards [cover,ft c,rt l (by omega)] with i hi forward' reverse' bal
    exact transfer (q i) forward' reverse' hi.1 (hi.2 bal)
  obtain ⟨M,hM⟩ := exists_nat_gt (three/τ)
  refine ⟨J*A,?_⟩
  filter_upwards [cap,good,pn.eventually (eventually_ge_atTop (M+1))] with i hi paid big
  intro v hv
  obtain ⟨l,lo,up,bal⟩ := select (q i) (n i) (w i) (by omega) hi
  have le := paid l (Finset.mem_Icc.mpr ⟨lo,up⟩) bal
  have scale : l*w i ≤ v := (Nat.mul_le_mul up hi).trans
    ((Nat.mul_assoc J A (n i)).symm.le.trans hv)
  have tiny : three ≤ τ*n i := by
    rw [mul_comm]
    exact (div_le_iff₀ pt).mp (hM.le.trans (by exact_mod_cast (show M ≤ n i by omega)))
  refine (cheaper (q i) (L i) scale).trans ?_
  have pl : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  apply le_of_mul_le_mul_left _ pl
  linarith only [le,mul_le_mul_of_nonneg_left tiny pl.le]

end DistinctPressure.PacketGain.Clock
