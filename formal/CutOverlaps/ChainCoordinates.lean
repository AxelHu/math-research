import CutOverlaps.HistoryStagePosterior
import CutOverlaps.PacketGainSampleLengths

/-! The state is the actual map W D, and the known suffix is its action as well. Neither the choice of a spelling nor its length is charged to the state. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Recover
open Dictionary Cells History History.Cylinder
open DistinctPressure Pressure Pressure.Interval PacketGain PacketGain.Stage
open Phase (period period_pos)

variable {A : Type*} [Fintype A] [Nonempty A] {G : Generators A}
    {s b E H F m N : ℕ} {a : Piece G} {B : Fin s → Piece G}
    {O : Type*} [Fintype O] [MeasurableSpace O] [MeasurableSingletonClass O]
    {J V : Type}

section
variable {U Y : Type*} {f : O → U} {g : O → Y}

omit [MeasurableSingletonClass O] in
/-- A function of the recorded data remains independent of the marker. -/
theorem forget {μ : Measure O} [IsProbabilityMeasure μ] {i : O → Fin s}
    (h : Route.Uniform μ i f) (same : ∀ u v, f u = f v → g u = g v) :
    Route.Uniform μ i g := by
  intro L
  let K (z : U) := if e : z ∈ range f then L (g e.choose) else 0
  have eq (u : O) : K (f u) = L (g u) := by
    have mem : f u ∈ range f := ⟨u,rfl⟩
    dsimp only [K]
    rw [dif_pos mem,same _ u mem.choose_spec]
  have test := h K
  simp_rw [eq] at test
  exact test

theorem same_label (eq : ∀ u v, f u = f v ↔ g u = g v) : label f = label g := by
  apply Cells.ext
  intro v
  exact Set.ext fun u => eq u v

end

def state (a : Piece G) (W : O → Piece G) (u : O) := ((W u).join a).act

def known (S : O → Piece G) (u : O) := (S u).act

def observed (a : Piece G) (B : Fin s → Piece G) (j : O → Fin s)
    (U W S : O → Piece G) (u : O) :=
  ((Cylinder.encoded (U u) a (B (j u)) (W u)).join (S u)).act

omit [Fintype O] [MeasurableSpace O] [MeasurableSingletonClass O] in
theorem show_map (j : O → Fin s) (U W S : O → Piece G) (u : O)
    (z : unitInterval) :
    observed a B j U W S u z =
      (U u).act (a.act ((B (j u)).act (state a W u (known S u z)))) := by
  simp only [observed,Cylinder.encoded,prefixMap,state,known,Piece.join_act]

def agree (a : Piece G) (W : O → Piece G) (R : O → J) (k : ℕ) :=
  ∀ v u, (∀ z, dist (state a W v z) (state a W u z) ≤ period k) → R v = R u

def diameter (a : Piece G) (B : Fin s → Piece G) (j : O → Fin s)
    (U W S : O → Piece G) (P : O → V) (k : ℕ) :=
  ∀ v u, P v = P u → ∀ z,
    dist (observed a B j U W S v z) (observed a B j U W S u z) ≤ period k

end CutOverlaps.Recover
end

/-! Keep a fixed admissible representative of each actual map only while applying the finite decoder. Relabeling the variables afterward restores the exact information inequality. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Recover
open Dictionary Cells History History.Cylinder
open DistinctPressure Pressure Pressure.Interval PacketGain PacketGain.Stage
open Phase (period period_pos)

variable {A : Type*} [Fintype A] [Nonempty A] {G : Generators A}
    {s b E H F m N : ℕ} {a : Piece G} {B : Fin s → Piece G}
    {O : Type*} [Fintype O] [MeasurableSpace O] [MeasurableSingletonClass O]
    {J V : Type}

theorem window (o : Cylinder.Window a B m b E H F)
    (μ : Measure O) [IsProbabilityMeasure μ]
    (j : O → Fin s) (U W S : O → Piece G) (R : O → J) (P : O → V)
    (pos : 0 < s) (ge : m ≤ N)
    (fair : Route.Uniform μ j (fun u => (known S u,state a W u)))
    (len : ∀ u, ((W u).join a).length ≤ b*m)
    (lab : agree a W R (E*m))
    (short : ∀ u v w, ((Cylinder.encoded (U u) a (B (j u)) (W v)).join (S w)).length ≤ H*N)
    (diam : diameter a B j U W S P (F*N)) :
    entropy μ univ (label R) (label (fun u => (P u,known S u,j u))) ≤
      Dictionary.price μ (state a W) / s + feeStamp m := by
  let X := range (state a W)
  let x := rangeFactorization (state a W)
  let pick (v : X) := v.property.choose
  let t (u : O) := (rangeFactorization (known S) u).property.choose
  have hx (u : O) : state a W (pick (x u)) = state a W u := (x u).property.choose_spec
  have hs (u : O) : known S (t u) = known S u :=
    (rangeFactorization (known S) u).property.choose_spec
  have ex (u v : O) : x u = x v ↔ state a W u = state a W v :=
    ⟨fun e => congrArg (fun p : X => p.val) e,fun e => Subtype.ext e⟩
  have es (u v : O) : (S ∘ t) u = (S ∘ t) v ↔ known S u = known S v := by
    refine ⟨fun e => (hs u).symm.trans ((congrArg Piece.act e).trans (hs v)),?_⟩
    intro e
    have h : rangeFactorization (known S) u = rangeFactorization (known S) v :=
      Subtype.ext e
    exact congrArg (fun z : range (known S) => S z.property.choose) h
  have hFair : Route.Uniform μ j (fun u => ((S ∘ t) u,x u)) := by
    apply forget fair
    intro u v e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    exact Prod.ext ((es u v).mpr e₁) ((ex u v).mpr e₂)
  have hR : (R ∘ pick) ∘ x = R := by
    funext u
    apply lab
    intro z
    rw [hx,dist_self]
    exact (period_pos _).le
  have hcond : label (fun u => (P u,(S ∘ t) u,j u)) =
      label (fun u => (P u,known S u,j u)) := by
    apply same_label
    intro u v
    simp only [Prod.mk.injEq,es]
  unfold Dictionary.price
  rw [← hcond,← same_label ex,← show label ((R ∘ pick) ∘ x) = label R by rw [hR]]
  refine o.posterior μ j x U (S ∘ t) (W ∘ pick) (R ∘ pick) P pos ge hFair
    (fun z => len (pick z)) (fun v u => lab (pick v) (pick u))
    (fun u => short u _ _) ?_
  intro v u eq z hz
  rw [line_apply _ hz,line_apply _ hz]
  have h := diam v u eq ⟨z,hz⟩
  rw [show_map,show_map] at h
  simp only [Cylinder.encoded,prefixMap,Function.comp_apply,Piece.join_act]
  simp only [←Real.dist_eq]
  change dist ((U v).act (a.act ((B (j v)).act (state a W (pick (x v)) (known S (t v) ⟨z,hz⟩)))))
    ((U u).act (a.act ((B (j u)).act (state a W (pick (x u)) (known S (t u) ⟨z,hz⟩))))) ≤ _
  rw [hx,hx,hs,hs]
  exact h

end CutOverlaps.Recover
end

/-! Single-composition recovery for the original interval system. The precision and the threshold do not depend on the length multiplier or the probability law. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Recover
open Dictionary Cells History History.Cylinder
open DistinctPressure Pressure Pressure.Interval PacketGain PacketGain.Stage
open Phase (period period_pos)

variable {A : Type*} [Fintype A] [Nonempty A] {G : Generators A}
    {s b E H F m N : ℕ} {a : Piece G} {B : Fin s → Piece G}
    {O : Type*} [Fintype O] [MeasurableSpace O] [MeasurableSingletonClass O]
    {J V : Type}

open Components

theorem transfer (G : Generators A)
    (hol : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, G.map i x = x)
    (np : ¬ Markers.Projective G.map) (i : A)
    {ε : ℝ} (pos : 0 < ε) (hs : 0 < s) (C₀ C₁ : ℝ) :
    ∀ᶠ ℓ : ℕ in atTop, ∃ B : Fin s → Scale.Support G.family.system (ℓ+1),
      Function.Injective B ∧ ∀ C₂ : ℝ, ∃ C₃ : ℕ, 0 < C₃ ∧ ∀ᶠ m : ℕ in atTop,
      let a := anchor G i (portion ε m)
      let M := fun k => (⟨ℓ+1,B k⟩ : Piece G)
      ∀ N ≥ m, ∀ (O : Type*) (J V : Type) [Fintype O] [MeasurableSpace O]
        [MeasurableSingletonClass O] (μ : Measure O) [IsProbabilityMeasure μ]
        (j : O → Fin s) (U W S : O → Piece G) (R : O → J) (P : O → V),
      Route.Uniform μ j (fun u => (known S u,state a W u)) →
      (∀ u, ((W u).length:ℝ) ≤ C₀*m) →
      (∀ v u, (∀ z, dist (state a W v z) (state a W u z) ≤ tolerance (C₁*m)) → R v = R u) →
      (∀ u, ((U u).length:ℝ) ≤ C₂*N) → (∀ u, ((S u).length:ℝ) ≤ C₂*N) →
      diameter a M j U W S P (C₃*N) →
      entropy μ univ (label R) (label (fun u => (P u,known S u,j u))) ≤
        Dictionary.price μ (state a W) / s + (Real.log 2 + 4*Real.log (m+1))/Real.log 2 := by
  obtain ⟨b,hb⟩ := exists_nat_ge C₀
  obtain ⟨E,hE⟩ := exists_nat_ge C₁
  obtain ⟨C,hC⟩ := exists_nat_ge ε
  have short (m : ℕ) : (anchor G i (portion ε m)).length ≤ C*m := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul]
    gcongr
  filter_upwards [Cylinder.markers G hol moves np i (portion_growth pos) s (b+C) E] with ℓ good
  obtain ⟨B,inj,sel⟩ := good
  refine ⟨B,inj,?_⟩
  intro C₂
  obtain ⟨H,hH⟩ := exists_nat_ge C₂
  obtain ⟨F,wins⟩ := sel (H+C+1+b+C+H)
  refine ⟨F+1,by omega,?_⟩
  filter_upwards [wins,eventually_ge_atTop (ℓ+1)] with m win le
  obtain ⟨o⟩ := win
  intro a M N ge O J V _ _ _ μ _ j U W S R P fair lw lab left right diam
  have round {d : ℝ} {k n r : ℕ} (hd : d ≤ k) (h : (r:ℝ) ≤ d*n) : r ≤ k*n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul]
    exact h.trans (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))
  refine window o μ j U W S R P hs ge fair ?_ ?_ ?_ ?_
  · intro u
    rw [Nat.add_mul]
    exact Nat.add_le_add (round hb (lw u)) (short _)
  · intro v u close
    refine lab v u fun z => (close z).trans (tolerance_anti ?_)
    rw [Nat.cast_mul]
    gcongr
  · intro u v w
    have l := round hH (left u)
    have r := round hH (right w)
    have wlen := (round hb (lw v)).trans (Nat.mul_le_mul_left b ge)
    have power : a.length ≤ C*N := (short m).trans (Nat.mul_le_mul_left C ge)
    change ((Cylinder.encoded (U u) a (M (j u)) (W v)).join (S w)).length ≤ _
    simp only [Cylinder.encoded,prefixMap,Piece.join,M,Nat.add_mul,Nat.one_mul]
    omega
  intro v u eq z
  exact (diam v u eq z).trans (Jet.anti (Nat.mul_le_mul_right N (Nat.le_succ F)))

end CutOverlaps.Recover
end
