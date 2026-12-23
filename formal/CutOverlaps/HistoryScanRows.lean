import CutOverlaps.HistoryScanWidth

/-! Once length, budget, frequency and marker hypotheses hold
eventually, the finite inequalities cost at most τ per site
on every sufficiently long row. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

open Disks Newton
variable {d v w j t H : ℕ} {z : Fin d → ℂ} {B : ℝ}
local notation "W" => RealMultipliers.word φ

variable {q : Pack A} {L h a b : ℕ} {e β : ℝ} {x y : Path q.R}

variable [Fintype A] (p : Normal F K D I V i r)
    {J s : ℕ} {T : Set (Path q.R)}
    (cap : ∀ x y, x ∈ I → y ∈ I → dist x y ≤ (2:ℝ)^J)

open Clock (Reserve entryFee unitFee)
variable {C E P U N : ℕ} {τ θ ρ : ℝ}

open Clock (totalDepth)
variable {Q : ℕ → Pack A} {n₀ s₀ h₀ : ℕ → ℕ} {M : ℕ}

include cap
theorem rows_all (pn : Tendsto n₀ atTop atTop) (pρ : 0 < ρ) (pt : 0 < τ)
    (C N P : ℕ) {E : ℝ}
    (prices : ∀ᶠ i in atTop, Dictionary.price (Q i).ν id ≤ N*n₀ i)
    (system : ∀ᶠ i in atTop, Costs (Q i) φ I E (2*ρ*n₀ i) (P*n₀ i))
    (loc : ∀ j, z j ∈ I) (large : 0 < B) (periods : B*period a ≤ e)
    (cheap : (N:ℝ) ≤ τ/4*U) (pu : 0 < U)
    (deep : ((totalDepth P C:ℝ)+1) ≤ M*ρ) (pm : 1 ≤ M)
    (widthStep : 1 ≤ b+a) (layers : ((C:ℝ)+2)*((a+2)*(2*d:ℕ)+1) ≤ τ/4*(b+a))
    (pb : 0 < β) (ub : β ≤ 1)
    (accurate : ∀ᶠ y : ℕ in atTop, ∀ l t : ℕ, 0 < t → l ≤ 2*U*t →
      Accurate φ I z B (t*y) (totalDepth P C*l*y))
    (size : ∀ᶠ i in atTop, ∀ a, n₀ i ≤ ((Q i).word a).length)
    (focus : ∀ᶠ i in atTop, Focus (Q i) φ I z B e β m (L*n₀ i)) :
    Rows p Q n₀ (fun i => width (Q i) φ) C τ := by
  let P₀ := max (max P (M*P)) (totalDepth P C)
  have p₁ : P ≤ P₀ := (le_max_left _ _).trans (le_max_left _ _)
  have p₂ : M*P ≤ P₀ := (le_max_right _ _).trans (le_max_left _ _)
  have p₃ : totalDepth P C ≤ P₀ := le_max_right _ _
  obtain ⟨θ,pos,lo,hi,small⟩ := Clock.pick_small (lt_min pρ one_pos) pt
    (reserveIndex P) (unitFee (reserveIndex P₀) C (2*d) a b β)
  have unit : θ ≤ 1 := by linarith only [(le_min_iff.mp lo).2]
  have rr := Clock.regime_eventually E P pos (le_min_iff.mp lo).1
  refine ⟨P,M,θ,pm,pos,?_,?_⟩
  · obtain ⟨l,r₀⟩ := rr.exists
    filter_upwards [system,pn.eventually r₀] with i hi reg
    exact (hi.wide reg.1).2
  have initial := Clock.long_enough pρ large
  filter_upwards [rr,eventually_ge_atTop U,eventually_ge_atTop L,
    Clock.integer_size L pos,Clock.integer_size (m*N) pos] with l hl ul ll budget clocks
  obtain ⟨t,live,tl,len,reach⟩ := Clock.suffix_pick U l pu ul
  rw [Nat.cast_mul] at clocks
  refine ⟨(P+1)*l,?_⟩
  filter_upwards [system,prices,pn.eventually hl,pn.eventually initial,
    pn.eventually (eventually_ge_atTop (b+a)),pn.eventually accurate,focus,
    pn.eventually (reserve_room θ pos J),size]
      with i sys scale h stage kn acc key base len₀
  have reg := h.1
  have wide := sys.wide reg
  have typ := sys.typical reg
  refine ⟨affordable p cap reg base wide.2 typ unit hi,?_⟩
  intro bal
  have one : 1 ≤ θ*n₀ i := by linarith only [base,Nat.cast_nonneg (α := ℝ) J]
  have pay := Clock.reserve (q := records (Q i)) pos pt one reg.rows reg.size
    cheap len budget clocks scale pb ub widthStep layers small
  exact finite p cap l reg.rows wide typ bal len₀ loc (acc l t live reach) key pay unit base
    p₁ p₂ p₃ deep periods large kn stage.2 (Nat.mul_le_mul_right (n₀ i) ll) tl

end CutOverlaps.History.Sets.Scan
