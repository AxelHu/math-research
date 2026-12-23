import CutOverlaps.PlaceSelectSplitBound

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Split
open Cells DistinctPressure DistinctPressure.PacketGain
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {a b c δ e t : ℝ} {x y : ℂ}

local notation "run" => RealMultipliers.word φ

variable {s : ℕ} {T R : Test A}

variable {C L N E : ℕ} {θ β : ℝ} {q : Pack A}

structure Exterior (d : Disks.Ground F K D I V i r) (E C : ℕ) : Prop where
  pos : 1 ≤ C
  cost : d.P*E + 1 ≤ C
  count : (Fintype.card A+1)*E ≤ C

theorem exterior (d : Disks.Ground F K D I V i r) (E : ℕ) :
    ∀ᶠ C : ℕ in atTop, Exterior d E C := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (d.P*E+1),
    eventually_ge_atTop ((Fintype.card A+1)*E)] with C p fee cost
  exact ⟨p,fee,cost⟩

theorem length_cost (d : Disks.Ground F K D I V i r) (U : List A) :
    loss φ I U ≤ d.P*(U.length:ℝ) := by
  have low := (d.slope U (d.base.sys.sub d.origin)).1
  have h := Pressure.bits_le (period_pos _) low
  rw [period,tolerance,Pressure.bits_two_rpow,Nat.cast_mul] at h
  refine (loss_le d _ d.origin).trans ?_
  rw [Shield.cost,bits,neg_div]
  exact neg_le.mpr h

theorem Exterior.short (outer : Exterior d E C) (small : tax d ≤ n)
    (U : List A) (size : U.length ≤ E*n) : fee d U ≤ C*n := by
  have hi := Nat.mul_le_mul_left d.P size
  rw [←Nat.mul_assoc] at hi
  have le : d.P*U.length+n ≤ C*n := by
    have h := Nat.mul_le_mul_right n outer.cost
    rw [Nat.add_mul,one_mul] at h
    exact (Nat.add_le_add_right hi n).trans h
  exact (add_le_add (length_cost d U) small).trans (by exact_mod_cast le)

omit [Fintype A] in
theorem shift_lists {Y : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ν : Measure Y) (P : Y → List A) (μ : Measure K) (c : Core F K)
    (h : Lists (image c ν P μ) N θ β) :
    Lens.Lists (ν.prod μ) (fun y => run (P y.1) y.2) N θ β := by
  obtain ⟨l⟩ := h
  have mp := eval_map c ν P μ
  exact ⟨⟨fun u => evaluate c P ⁻¹' l.set u,
    fun u => mp.measurable (l.meas u),
    fun u => (l.mass u).trans_eq (mp.measureReal_preimage (l.meas u).nullMeasurableSet).symm,
    l.keep,l.size,fun u y hy => l.selected u _ hy⟩⟩

structure Uniform (d : Disks.Ground F K D I V i r) (q : Pack A)
    (n L C E : ℕ) (θ β : ℝ) : Prop where
  power : q.Spread d.base n ((dimH K).toReal/2) (16*C)
  base : ∀ N, L*n ≤ N → Lens.Lists (q.seedLaw d.base) (Subtype.val : K → ℂ) N θ β
  shifted : ∀ {Y : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (P : Y → List A),
    (∀ i, (P i).length ≤ E*n) → ∀ N, L*n ≤ N →
      Lens.Lists (ν.prod (q.seedLaw d.base)) (fun y => run (P y.1) y.2) N θ β

theorem Ready.uniform (h : Ready d n k C a (dimH K).toReal)
    (body : Batch d n k a (C*n) q.ν q.word)
    (outer : Exterior d E C) (room : Room C L (dimH K).toReal θ β)
    (large : L ≤ k) : Uniform d q n L C E θ β := by
  refine ⟨?_,?_,?_⟩
  · intro v x
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact h.power body (room.ample large) v x
  · intro N len
    have positive := (Nat.mul_pos room.positive h.long).trans_le len
    have high := h.upper body
    exact retain d.base.core.compact (h.floor (h.sparse body)) (high.weaken (by
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) C) (Nat.cast_nonneg n)]))
      positive h.depth large len room.wide room.budget room.positive
  intro Y _ _ _ ν _ P short N len
  have positive := (Nat.mul_pos room.positive h.long).trans_le len
  have pay : Dictionary.price ν P ≤ C*n := by
    refine (exterior_price ν P short).trans ?_
    rw [←Nat.mul_assoc,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr outer.count) (Nat.cast_nonneg _)
  have charge (j : Y) : fee d (P j) ≤ C*n :=
    outer.short (by linarith only [h.toll_le,Nat.cast_nonneg (α := ℝ) (reach d)]) _ (short j)
  exact shift_lists ν P _ d.base.core (retain d.base.core.compact (h.shifted body ν P charge)
    (h.shifted_upper body ν P charge pay) positive h.depth large len room.wide room.budget room.positive)

theorem uniform (small : (dimH K).toReal ≤ 2) (outer : Exterior d E C)
    (room : Room C L (dimH K).toReal θ β) (large : L ≤ k)
    (pos : 0 ≤ a) (below : a ≤ (dimH K).toReal) (approx : ((dimH K).toReal-a)*k ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {q : Pack A}, Batch d n k a (C*n) q.ν q.word →
      Uniform d q n L C E θ β := by
  filter_upwards [room.ready d large outer.pos small pos below approx] with n h
  exact fun {q} body => h.uniform (q := q) body outer room large

end Split

end CutOverlaps.History.Sets
