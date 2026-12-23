import CutOverlaps.HistoryTailRoom

/-! The two claims of §4.8 with uniform quantifiers. The coefficient
of the outer spelling length is supplied before the list threshold. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

variable {C L N : ℕ} {θ β : ℝ} {q : Source K}

structure Exterior (G : Generators σ) (R C : ℕ) : Prop where
  pos : 1 ≤ C
  cost : (R:ℝ)*(-Pressure.bits G.lo)+1 ≤ C
  price : (1+G.family.system.letters.card)*R ≤ C

theorem exterior (G : Generators σ) (R : ℕ) : ∀ᶠ C : ℕ in atTop, Exterior G R C := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop ((1+G.family.system.letters.card)*R),
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((R:ℝ)*(-Pressure.bits G.lo)+1))] with C p fee cost
  exact ⟨p,cost,fee⟩

structure Uniform (G : Generators σ) (q : Source K) (n L C R : ℕ) (θ β : ℝ) : Prop where
  power : ∀ v : ℕ, ∀ x : ℝ, q.seedLaw.real
    {z : unitInterval | (z:ℝ) ∈ Icc x (x+period v)} ≤
      (2:ℝ)^(-(dimH K).toReal/2*v+8*C*n)
  base : ∀ N, L*n ≤ N → Lists q.seedLaw N θ β
  shifted : ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (ν : Measure A) [IsProbabilityMeasure ν] (P : A → Piece G),
    (∀ i, (P i).length ≤ R*n) → ∀ N, L*n ≤ N → Lists (image ν P q.seedLaw) N θ β

variable {R : ℕ}

theorem Ready.uniform (h : Ready D n k C a (dimH K).toReal) {r : Original G q}
    (body : Realization D r n k C a) (compact : IsCompact K) (live : K.Nonempty)
    (outer : Exterior G R C) (room : Room C L (dimH K).toReal θ β)
    (large : L ≤ k) : Uniform G q n L C R θ β := by
  refine ⟨h.power body (room.ample large),?_,?_⟩
  · intro N len
    have positive := (Nat.mul_pos room.positive h.long).trans_le len
    have high := h.upper body compact live
    exact retain (h.floor (h.sparse body)) (high.weaken (by
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) C) (Nat.cast_nonneg n)]))
      positive h.depth large len room.wide room.budget room.positive
  intro A _ _ _ ν _ P short N len
  have positive := (Nat.mul_pos room.positive h.long).trans_le len
  have pay : Dictionary.price ν P ≤ C*n := by
    refine (exterior_price ν P short).trans ?_
    rw [←Nat.mul_assoc,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr outer.price) (Nat.cast_nonneg _)
  have fee (i : A) : charge D (P i) ≤ C*n := by
    have hi := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (short i))
      (generator_cost_nn G)
    rw [Nat.cast_mul] at hi
    unfold charge
    linarith only [cost_length (P i),hi,h.toll_le,
      mul_le_mul_of_nonneg_right outer.cost (Nat.cast_nonneg n)]
  exact retain (h.shifted body ν P fee) (h.shifted_upper body compact live ν P fee pay)
    positive h.depth large len room.wide room.budget room.positive

theorem uniform (D : Distortion.Data G.map Line.segment) (compact : IsCompact K)
    (live : K.Nonempty) (small : (dimH K).toReal ≤ 1) (outer : Exterior G R C)
    (room : Room C L (dimH K).toReal θ β) (large : L ≤ k)
    (pos : 0 ≤ a) (below : a ≤ (dimH K).toReal) (approx : ((dimH K).toReal-a)*k ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {q : Source K} (r : Original G q),
      Realization D r n k C a → Uniform G q n L C R θ β := by
  filter_upwards [room.ready D large outer.pos small pos below approx] with n h
  exact fun _ body => h.uniform body compact live outer room large

end CutOverlaps.History.Tail
