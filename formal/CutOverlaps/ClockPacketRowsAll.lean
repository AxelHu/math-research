import CutOverlaps.ClockPacketAffordable

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Components Phase Pressure Pressure.Interval History.Cylinder
open scoped Classical

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {r : Original G q}
    {f g : σ} {s h m d : ℕ} {x y : ℝ}

variable {R U A C N J H a b c : ℕ} {B η θ ρ τ : ℝ}

variable {D : Distortion.Data G.map Line.segment} {n s₀ h₀ : ℕ → ℕ}
    {Q : ℕ → Source K}
open Topology
open History.Tail (toll)


theorem rows_all (pn : Tendsto n atTop atTop) (pρ : 0 < ρ) (pt : 0 < τ)
    (C N A : ℕ) {E : ℝ} {z : Fin d → ℝ} {M L : ℕ} {β : ℝ}
    (prices : ∀ᶠ i in atTop, price (Q i).ν id ≤ N*n i)
    (system : ∀ᶠ i in atTop, Costs (Q i) E (2*ρ*n i) (A*n i))
    (loc : ∀ j, z j ∈ Line.segment)
    (large : 1 ≤ B) (periods : B*period (b+a) ≤ period c/8)
    (cheap : (N:ℝ) ≤ τ/4*U) (pu : 0 < U)
    (deep : ((totalDepth A C:ℝ)+1) ≤ M*ρ) (pm : 1 ≤ M)
    (widthStep : 1 ≤ b+a) (layers : ((C:ℝ)+2)*((a+2)*d+1) ≤ τ/4*(b+a))
    (pb : 0 < β) (ub : β ≤ 1)
    (accurate : ∀ᶠ y : ℕ in atTop, ∀ l t : ℕ, 0 < t → l ≤ 2*U*t →
      Accurate G z B (t*y) (totalDepth A C*l*y))
    (focus : ∀ᶠ i in atTop, ∃ r : Original G (Q i),
      (∀ a, n i ≤ (r.piece a).length) ∧ Focus r z B (period c) β m b (L*n i)) :
    Rows Q n (fun i => width (Q i)) C τ := by
  let P₀ := max (max A (M*A)) (totalDepth A C)
  have p₁ : A ≤ P₀ := (le_max_left _ _).trans (le_max_left _ _)
  have p₂ : M*A ≤ P₀ := (le_max_right _ _).trans (le_max_left _ _)
  have p₃ : totalDepth A C ≤ P₀ := le_max_right _ _
  obtain ⟨θ,pos,lo,hi,small⟩ := pick_small pρ pt A (unitFee P₀ C d a b β)
  have rr := regime_eventually E A pos lo
  refine ⟨A,M,θ,pm,pos,?_,?_⟩
  · obtain ⟨l,r₀⟩ := rr.exists
    filter_upwards [system,pn.eventually r₀] with i hi reg
    exact (hi.wide reg.1).2
  have initial := long_enough pρ (zero_lt_one.trans_le large)
  filter_upwards [rr,eventually_ge_atTop U,eventually_ge_atTop L,
    integer_size L pos,integer_size (m*N) pos] with l hl ul ll budget clocks
  obtain ⟨t,live,tl,len,cap⟩ := suffix_pick U l pu ul
  rw [Nat.cast_mul] at clocks
  refine ⟨(A+1)*l,?_⟩
  filter_upwards [system,prices,pn.eventually hl,pn.eventually initial,
    pn.eventually (eventually_ge_atTop (b+a)),pn.eventually accurate,focus]
      with i sys scale h stage kn acc ready
  obtain ⟨reg,base⟩ := h
  obtain ⟨r,size,key⟩ := ready
  have wide := sys.wide reg
  have typ := sys.typical reg
  refine ⟨affordable reg base wide.2 typ hi,?_⟩
  intro bal
  have one : 1 ≤ θ*n i := by linarith only [base,three_nonneg]
  have pay := reserve pos pt one reg.rows reg.size cheap len budget clocks scale pb ub
    widthStep layers small
  exact finite l reg.rows reg.size wide typ bal size loc (acc l t live cap) key pay base
    p₁ p₂ p₃ deep periods (zero_lt_one.trans_le large) kn stage.1 stage.2
    (Nat.mul_le_mul_right (n i) ll) tl

end DistinctPressure.PacketGain.Clock
