import CutOverlaps.RotationBallot
import CutOverlaps.RotationMeasurability

/-! Compared with the two independent words of length m = ⌊√n⌋+1,
the largest test length is still only logarithmic. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Rhythm
open Ballot PacketTest
open Probe Independent Orbit

def rangeAt (C : ℝ) (m : ℕ) := C*(1+Grid.symbolBits m)

theorem compare (n : ℕ) :
    1 + Grid.symbolBits (n+3) ≤ 3 * (1 + Grid.symbolBits (delay n)) := by
  have hn : (1:ℝ) ≤ delay n := by
    exact_mod_cast (show 1 ≤ delay n from Nat.succ_pos _)
  have h : ((n+3:ℕ):ℝ) ≤ 2^2*(delay n:ℝ)^2 := by
    have e : n < (delay n)^2 := Nat.lt_succ_sqrt' n
    exact_mod_cast (show n+3 ≤ 2^2*(delay n)^2 by omega)
  have le := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by norm_num) (pow_ne_zero 2 (show (delay n:ℝ) ≠ 0 by linarith only [hn])),
    Real.log_pow,Real.log_pow,Nat.cast_ofNat] at le
  have p2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold Grid.symbolBits
  field_simp
  linarith only [le,Real.log_nonneg hn]

theorem short {ε C : ℝ} (pe : 0 < ε) (pc : 0 < C) :
    ∀ᶠ m : ℕ in atTop, rangeAt C m ≤ ε*m := by
  have p2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have q : 0 < ε * Real.log 2 / (2*C) := by positivity
  filter_upwards [Book.absorbs (half_pos pe) C,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (Real.isLittleO_log_id_atTop.bound q)] with m one small
  change ‖Real.log (m:ℝ)‖ ≤ ε * Real.log 2 / (2*C)*‖(m:ℝ)‖ at small
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)] at small
  have le : C*Grid.symbolBits m ≤ ε/2*m := by
    have high := (Real.le_norm_self _).trans small
    unfold Grid.symbolBits
    field_simp at high ⊢
    linarith only [high]
  unfold rangeAt
  linarith only [le,one]

theorem budget (A K : Type*) [Fintype A] [Fintype K] {M : ℕ} (pm : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, Distribution.maxLength A K M n ≤ rangeAt C (delay n) := by
  let D := Levels.order A K K (Distribution.exponent A)
  refine ⟨M*((2*(D:ℝ)+1)*3),by positivity,fun n => ?_⟩
  change (M:ℝ)*((2*D+1)*(1+Grid.symbolBits (n+3))) ≤ _
  unfold rangeAt
  rw [mul_assoc (M:ℝ) _ (1+Grid.symbolBits (delay n)),mul_assoc _ 3]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (compare n) (by positivity))
    (Nat.cast_nonneg _)

end Rhythm
end CutOverlaps.Dictionary.MetricCode
end

/-! A fixed positive fraction of the test length can pay for every error.
Round downward to the nearest experiment length, losing at most a factor two. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Rhythm
open Ballot PacketTest
open Probe Independent Orbit

theorem margin {ε b d : ℝ} (pe : 0 < ε) (pb : 0 < b) (pd : 0 < d) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ L : ℕ in atTop, ∀ h : ℕ, L ≤ 4*h →
      SpaceFor (κ*L) ε b d L h := by
  let κ := min (1/8:ℝ) (min (ε/128) (min (d/8) (b/8)))
  have pos : 0 < κ := by unfold κ; positivity
  have first : κ ≤ 1/8 := min_le_left _ _
  have more : κ ≤ min (ε/128) (min (d/8) (b/8)) := min_le_right _ _
  have second := more.trans (min_le_left _ _)
  have last := more.trans (min_le_right _ _)
  have third := last.trans (min_le_left _ _)
  have fourth := last.trans (min_le_right _ _)
  refine ⟨κ,pos,?_⟩
  filter_upwards [Book.absorbs pos 4] with L high
  intro h le
  have e : (L:ℝ) ≤ 4*h := by exact_mod_cast le
  have nn := Nat.cast_nonneg (α := ℝ) L
  have big : 4*(κ*L)+1 ≤ ε/4*h := by
    linarith only [high,mul_le_mul_of_nonneg_right second nn,mul_le_mul_of_nonneg_left e pe.le]
  exact ⟨by linarith only [high,mul_le_mul_of_nonneg_right first nn],big,
    by linarith only [big,high],
    by linarith only [high,mul_le_mul_of_nonneg_right third nn,mul_le_mul_of_nonneg_left e pd.le],
    by linarith only [high,mul_le_mul_of_nonneg_right fourth nn,mul_le_mul_of_nonneg_left e pb.le]⟩

theorem round {u : ℕ} (pu : 0 < u) (P : ℕ → Prop) (large : ∀ᶠ N : ℕ in atTop, P N) :
    ∀ᶠ L : ℕ in atTop, ∃ N, P N ∧ u*N + u*N ≤ L ∧ L ≤ 4*(u*N) := by
  obtain ⟨R,good⟩ := eventually_atTop.mp large
  filter_upwards [eventually_ge_atTop (2*u*(R+1))] with L big
  have pos : 0 < 2*u := by omega
  let N := L/(2*u)
  have le : R+1 ≤ N := (Nat.le_div_iff_mul_le pos).mpr (by simpa [mul_comm] using big)
  have mul : 2*u*N ≤ L := Nat.mul_div_le _ _
  have extra : L < 2*u*(N+1) := Nat.lt_mul_div_succ L pos
  have one : u ≤ u*N := Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at extra
  rw [Nat.mul_assoc] at mul
  exact ⟨N,good N (by omega),by omega,by omega⟩

end Rhythm
end CutOverlaps.Dictionary.MetricCode
end

/-! Select the resolution from the test length alone. The sampling law is
introduced afterwards and needs only the stated rotational stability. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Rhythm
open Ballot PacketTest
open Probe Independent Orbit
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {n m j L h : ℕ} {x y z w i t : Path A} {a κ ε : ℝ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)
variable {T : Finset (Axis K)} {D β : ℝ} {S : Finset (Path A)}
variable {M : Set (Turn K)} {C : ℝ}
variable {ν : ℕ → Measure (Path A)} [∀ j, IsProbabilityMeasure (ν j)]
    {γ d b : ℝ} {G : ℕ → Set (Path A)} {W : Set (Path A)}

def Ready (V F : Plane K) (M : Set (Turn K)) (κ : ℝ) (L : ℕ) :=
  ∃ h : ℕ, h+h ≤ L ∧ ∀ m ≥ L, ∀ ν : ℕ → Measure (Path A),
    (∀ j, IsProbabilityMeasure (ν j)) → Transport.stable s V M (ν m) m h (2*Probe.size K) →
      ∃ T D ε b d W G, Evidence r norm p ν T V F D ε b d Ballot.loss m h W G ∧
        SpaceFor (κ*L) ε b d L h

theorem ready (hp : p.Positive) (v : invariant s V) (high : strictAbove r norm p V)
    (span : Probe.full V (Natural.code r norm)) (input : Orbit.tangent V F M) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ L : ℕ in atTop, Ready r norm p V F M κ L := by
  let w := PacketTest.width K+PacketTest.width K
  obtain ⟨T,_,ε,pe,_,data⟩ := Arc.of_strict r (normalized norm V) p hp
    (fun _ => strict r norm p v high)
  obtain ⟨d,pd,test⟩ := Strike.of_span r norm p hp span v
    (show 0 < ε/4 by positivity) loss_pos
  obtain ⟨u,pu,draw⟩ := Transport.hits r (normalized norm V) p input data
    (mul_pos (by norm_num : (0:ℝ)<2) (Probe.size_pos K)) pe loss_pos
  obtain ⟨b,pb,good⟩ := draw w
  have grows : Tendsto (fun N => u*N) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left i pu) tendsto_id
  have base := (grows.eventually (data.typical Ballot.loss loss_pos)).and
    ((grows.eventually (data.shifted w)).and (grows.eventually test))
  obtain ⟨κ,pk,fits⟩ := margin pe pb pd
  refine ⟨κ,pk,?_⟩
  filter_upwards [fits,round pu _ (base.and good)] with L room roundL
  obtain ⟨N,⟨⟨typ,shifted,W,fix,small,probe⟩,G,sparse,turn⟩,length,wide⟩ := roundL
  refine ⟨u*N,length,fun m hm ν prob stable =>
    ⟨T,dim r (normalized norm V) p,ε,b,d,W,G,?_,room _ wide⟩⟩
  exact ⟨typ,shifted,⟨fix.meas,small⟩,probe m (by omega),fun i => (sparse i).2,
    turn m (ν m) (prob m) stable⟩

end Rhythm
end CutOverlaps.Dictionary.MetricCode
end

/-! The test now requires only rotational couplings at logarithmic scales. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Rhythm
open Ballot PacketTest
open Probe Independent Orbit
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {n m j L h : ℕ} {x y z w i t : Path A} {a κ ε : ℝ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)
variable {T : Finset (Axis K)} {D β : ℝ} {S : Finset (Path A)}
variable {M : Set (Turn K)} {C : ℝ}
variable {ν : ℕ → Measure (Path A)} [∀ j, IsProbabilityMeasure (ν j)]
    {γ d b : ℝ} {G : ℕ → Set (Path A)} {W : Set (Path A)}

def Steady (s : A → RatioMark K) (V : Plane K) (M : Set (Turn K))
    (ν : ℕ → Measure (Path A)) :=
  ∀ C : ℝ, 0 < C → ∀ᶠ m in atTop, ∀ h : ℕ, h ≤ rangeAt C m →
    Transport.stable s V M (ν m) m h (2*Probe.size K)

theorem prepare (hp : p.Positive) (v : invariant s V) (f : invariant s F) (sub : V ≤ F)
    (high : strictAbove r norm p V) (span : Probe.full V (Natural.code r norm))
    (input : Orbit.tangent V F M) (habit : Steady s V M ν) :
    Independent.preparation r norm p ν V F := by
  obtain ⟨κ,pos,all⟩ := ready r norm p hp v high span input
  obtain ⟨L₀,works⟩ := eventually_atTop.mp all
  let B := ⌈r.hi⌉₊ + 1
  refine ⟨B,Nat.succ_pos _,κ,pos,fun M pm => ⟨L₀,?_⟩⟩
  obtain ⟨C,pc,bound⟩ := budget A K pm
  filter_upwards [delay_grows.eventually (habit C pc),
    delay_grows.eventually (short r.positive pc),
    delay_grows.eventually (short zero_lt_one pc)] with n steady tiny fits
  intro j hi L even long cap
  obtain ⟨h,add,run⟩ := works L long
  have small := cap.trans (bound n)
  have late : L ≤ delay n := Nat.cast_le.mp (small.trans (by simpa only [one_mul] using fits))
  have st := steady h ((Nat.cast_le.mpr (by omega : h ≤ L)).trans small)
  obtain ⟨T,D,ε,b,d,W,G,ok,enough⟩ := run (delay n) late ν (fun _ => inferInstance) st
  have depth : r.hi*↑(delay n) ≤ j := by
    have le : r.hi ≤ B := (Nat.le_ceil _).trans
      (Nat.cast_le.mpr (Nat.le_succ ⌈r.hi⌉₊))
    exact (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)).trans (by exact_mod_cast hi)
  have q : PacketTest.Setup r V F (delay n) j L h :=
    ⟨v,f,sub,even,small.trans tiny,depth,add⟩
  exact Ballot.succeeds r norm p q ok enough n

end Rhythm
end CutOverlaps.Dictionary.MetricCode
end

/-! A purely rotational sufficient condition for the dimension formula.
No geometric entropy, list, or packet estimates are external inputs. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Rhythm
open Ballot PacketTest
open Probe Independent Orbit
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {n m j L h : ℕ} {x y z w i t : Path A} {a κ ε : ℝ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)
variable {T : Finset (Axis K)} {D β : ℝ} {S : Finset (Path A)}
variable {M : Set (Turn K)} {C : ℝ}
variable {ν : ℕ → Measure (Path A)} [∀ j, IsProbabilityMeasure (ν j)]
    {γ d b : ℝ} {G : ℕ → Set (Path A)} {W : Set (Path A)}

def Smooth (s : A → RatioMark K) (V : Plane K) :=
  ∃ F, V ≤ F ∧ ∃ f : invariant s F, rateOf (normalRotation f) p = 0 ∧
    ∃ M : Set (Turn K), Orbit.tangent V F M ∧
      ∃ ν : ℕ → Measure (Path A), (∀ j, IsProbabilityMeasure (ν j)) ∧
        controlled p ν ∧ Steady s V M ν

omit [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] [Nonempty A] in
theorem full_mono {L : Plane K} {Y : Path A → Space K} (span : Probe.full L Y)
    (le : L ≤ V) : Probe.full V Y := by
  unfold Probe.full at *
  exact top_unique (span.ge.trans (sup_le_sup_right le _))

variable {L' : Plane K}

theorem entry (contract : ∀ a, (s a).ratio < 1) (hp : p.Positive)
    (l : invariant s L') {b : A → Space K} (into : ∀ i, b i ∈ L')
    {B : ℝ} (pos : 0 < B) (eq : ∀ i, B • c i = b i)
    (span : Probe.full L'ᗮ (Natural.code r norm))
    (build : ∀ V, L'ᗮ ≤ V → ∀ v : invariant s V, 3 ≤ finrank ℝ (↥Vᗮ) →
      0 < rateOf (normalRotation v) p → strictAbove r norm p V → Smooth p s V) :
    onSpan l into p := by
  refine Independent.entry r norm p contract hp l into pos eq span ?_
  intro V le v dim rate high
  obtain ⟨F,sub,f,zero,M,tangent,θ,prob,control,habit⟩ := build V le v dim rate high
  exact ⟨F,sub,f,zero,θ,prob,control,prepare r norm p hp v f sub high
    (full_mono span le) tangent habit⟩

end Rhythm
end CutOverlaps.Dictionary.MetricCode
end
