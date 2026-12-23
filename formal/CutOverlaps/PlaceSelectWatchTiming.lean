import CutOverlaps.PlaceSelectWatchBoot

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Watch
open DistinctPressure DistinctPressure.PacketGain

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (d : Disks.Ground F K D I V i r)
    (c : Locate.Atlas I V) {C ε θ ζ : ℝ} (a : Lens.Precision D ε θ)
    {M L B G E R L₀ V₀ H₀ F₀ : ℕ}


structure Timing (d : Disks.Ground F K D I V i r) (c : Locate.Atlas I V)
    (a : Lens.Precision D ε θ) (C ζ : ℝ) (M L B E R L₀ V₀ H₀ F₀ n : ℕ) (x : ℝ) : Prop where
  pos : 0 < n
  live : 0 < ⌈x^2⌉₊
  many : 1 ≤ ε/4*⌈x^2⌉₊
  list : H₀ ≤ ⌈x^2⌉₊
  excess : E ≤ ⌈x^2⌉₊
  long : F₀*B ≤ ⌈x^2⌉₊
  budget : let m := n*⌈x^2⌉₊
    Locate.Budget d c C m (M*m) ((d.P*(L+L))*m) (V₀*m+2) 0 (R*(L₀*m)) (L₀*m)
  count : Lens.Count d a C M R L₀ (n*⌈x^2⌉₊)
  gaps : Locate.Gaps (n*⌈x^2⌉₊) ((2+ζ)*x) ((2+2*ζ)*x) (depth ((2+5*ζ)*x))
  last : ⌈(2+2*ζ)*x⌉₊ ≤ 3*(n*⌈x^2⌉₊)
  width : (n*⌈x^2⌉₊)*(n*⌈x^2⌉₊) ≤ depth x

theorem timing (pos : 0 < ε) (hz : 0 < ζ) (tiny : ζ < 1/20)
    (live : 0 < L₀) (cap : (M:ℝ) ≤ a.κ/2*L₀)
    (pv : 0 < V₀) (pc : 0 ≤ C) (L B E R H₀ F₀ : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, n ≤ x →
      Timing d c a C ζ M L B E R L₀ V₀ H₀ F₀ n x := by
  obtain ⟨m₁,pay⟩ := eventually_atTop.mp
    (Locate.budgets d c C M (d.P*(L+L)) 0 (V₀+2) (R*L₀+L₀))
  obtain ⟨m₂,read⟩ := eventually_atTop.mp (Lens.count d a pc live cap R)
  filter_upwards [eventually_ge_atTop m₁,eventually_ge_atTop m₂,
    eventually_ge_atTop 1,eventually_ge_atTop H₀,eventually_ge_atTop E,eventually_ge_atTop (F₀*B),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/(ε/4))),
    Locate.row hz tiny] with n fit fine big list high long enough row
  intro x hx
  have one : 1 ≤ x := (show (1:ℝ) ≤ n by exact_mod_cast big).trans hx
  have step : n ≤ ⌈x^2⌉₊ := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact hx.trans ((le_self_pow₀ one (by decide : (2:ℕ) ≠ 0)).trans (Nat.le_ceil _))
  have hk := big.trans step
  have many := (div_le_iff₀' (by positivity : 0 < ε/4)).mp
    (enough.trans (Nat.cast_le.mpr step))
  have len := Nat.le_mul_of_pos_right n hk
  obtain ⟨gaps,last,width⟩ := row x hx
  refine ⟨big,hk,many,list.trans step,high.trans step,long.trans step,?_,
    read _ (fine.trans len),gaps,last,width⟩
  intro m
  have hm := big.trans len
  refine pay _ (fit.trans len) _ _ _ _ ?_ ?_ (Nat.zero_le _) ?_
    (Nat.le_mul_of_pos_left _ live) ?_
  · exact (Nat.le_mul_of_pos_left _ pv).trans (Nat.le_add_right _ _)
  · rw [Nat.add_mul]
    exact Nat.add_le_add le_rfl (Nat.le_mul_of_pos_right _ hm)
  · rw [Nat.add_mul,Nat.mul_assoc]
    exact Nat.le_add_right _ _
  · rw [Nat.add_mul]
    exact Nat.le_add_left _ _

end Watch

end CutOverlaps.History.Sets
