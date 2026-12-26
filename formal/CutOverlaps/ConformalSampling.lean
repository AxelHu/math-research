import CutOverlaps.ConformalEvents
import CutOverlaps.PointRecovery

/-! Distribution of a concatenation of successive independent samples. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
open Dictionary.MetricCode.Independent
variable {A : Type*} [MeasurableSpace A] {n h m : ℕ}

def chain (n h m : ℕ) (x : Path A × Path A × Path A × Path A) :=
  joinAt n (x.1,joinAt h (x.2.1,joinAt m x.2.2))

theorem chain_meas : Measurable (chain (A := A) n h m) :=
  (measurable_joinAt _).comp (measurable_fst.prodMk
    (((measurable_joinAt _).comp (measurable_fst.prodMk
      ((measurable_joinAt _).comp measurable_snd))).comp measurable_snd))

variable (μ ν : Measure (Path A)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
def paths := μ.prod (μ.prod (ν.prod μ))

theorem chain_law (n h m : ℕ) : (paths μ ν).map (chain n h m) =
    glue n μ (glue h μ (glue m ν μ)) := by
  let s := joinAt (A := A) h ∘ Prod.map id (joinAt m)
  have ms : Measurable s := (measurable_joinAt h).comp (measurable_id.prodMap (measurable_joinAt m))
  have e : chain (A := A) n h m = joinAt n ∘ Prod.map id s := rfl
  unfold s at ms
  unfold s at e
  rw [e,paths,←Measure.map_map (measurable_joinAt _) (measurable_id.prodMap ms),
    ←Measure.map_prod_map _ _ measurable_id ms,Measure.map_id,
    ←Measure.map_map (measurable_joinAt _) (measurable_id.prodMap (measurable_joinAt _)),
    ←Measure.map_prod_map _ _ measurable_id (measurable_joinAt _),Measure.map_id]
  rfl

def package (n h m : ℕ) : Path A × Path A × Path A × Path A →
    Word A n × Word A h × Word A m × Path A :=
  Prod.map (block 0 n) (Prod.map (block 0 h) (Prod.map (block 0 m) id))

theorem package_meas : Measurable (package (A := A) n h m) :=
  (measurable_block _ _).prodMap ((measurable_block _ _).prodMap
    ((measurable_block _ _).prodMap measurable_id))

theorem package_law (n h m : ℕ) : (paths μ ν).map (package n h m) =
    (μ.map (block 0 n)).prod ((μ.map (block 0 h)).prod ((ν.map (block 0 m)).prod μ)) := by
  rw [paths,package,←Measure.map_prod_map _ _ (measurable_block _ _)
      ((measurable_block _ _).prodMap ((measurable_block _ _).prodMap measurable_id)),
    ←Measure.map_prod_map _ _ (measurable_block _ _)
      ((measurable_block _ _).prodMap measurable_id),
    ←Measure.map_prod_map _ _ (measurable_block _ _) measurable_id,Measure.map_id]

end Bearing
end CutOverlaps.Lorentz
end

/-! Recover the three spellings and the nonnegative terminal tail from the observed path. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
open Dictionary.MetricCode.Independent
variable {A : Type*} [MeasurableSpace A] {n h m : ℕ}

def split (n h m : ℕ) (x : Path A) : Word A n × Word A h × Word A m × Path A :=
  (block 0 n x,block 0 h (shift n x),block 0 m (shift h (shift n x)),
    shift m (shift h (shift n x)))

theorem split_meas : Measurable (split (A := A) n h m) :=
  (measurable_block _ _).prodMk (((measurable_block _ _).prodMk
    (((measurable_block _ _).prodMk (measurable_shift _)).comp (measurable_shift _))).comp
      (measurable_shift _))

omit [MeasurableSpace A] in
theorem split_part {x y z : Path A} (eq : ∀ i : ℤ, 0 ≤ i → x i = joinAt n (y,z) i) :
    block 0 n x = block 0 n y ∧ ∀ i : ℤ, 0 ≤ i → shift n x i = z i := by
  constructor
  · rw [←front_block n y z]
    exact funext fun i => eq _ (by omega)
  intro i hi
  exact (eq _ (add_nonneg hi (by omega))).trans (fresh_tail n y z i hi)

omit [MeasurableSpace A] in
theorem split_chain (n h m : ℕ) (x : Path A × Path A × Path A × Path A) :
    let y := split n h m (chain n h m x)
    let z := package n h m x
    y.1 = z.1 ∧ y.2.1 = z.2.1 ∧ y.2.2.1 = z.2.2.1 ∧
      ∀ i : ℤ, 0 ≤ i → y.2.2.2 i = z.2.2.2 i := by
  obtain ⟨e,r⟩ := split_part (fresh_tail n x.1 (joinAt h (x.2.1,joinAt m x.2.2)))
  obtain ⟨a,b⟩ := split_part r
  exact ⟨front_block _ _ _,e,a,b⟩

omit [MeasurableSpace A] in
theorem blocks_together (x y : Path A)
    (eq : block 0 (h+m) (shift n y) = block 0 (h+m) (shift n x)) :
    (split n h m y).2.1 = (split n h m x).2.1 ∧
    (split n h m y).2.2.1 = (split n h m x).2.2.1 := by
  constructor
  · exact funext fun i => congrFun eq ⟨i,by omega⟩
  funext i
  have e := congrFun eq ⟨i.val+h,by omega⟩
  simpa [split,block,shift] using e

end Bearing
end CutOverlaps.Lorentz
end

/-! The spatial observation is exactly the image of the terminal path in the concatenated chart. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
open Angles
variable {A ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [FiniteDimensional ℝ E]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
  {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f} (ho : o ∈ Ω)
  {p : Process A} {e : OrthonormalBasis ι ℝ E} {α β L : ℝ} {k C M D : ℕ}
  {F G : Lift E} (m : Pulse.Marker q e p α β k C M)
local notation "K₀" => range (Core.point f o)
local notation "J₀" => Word A m.m
local notation "μ₀" => m.ν.map (block 0 m.m)

variable [MeasurableSpace E] [BorelSpace E] {N R : ℕ} {T : Finset (Core.UnitVector E)}
local notation "d₀" => q.readings ho N T
variable {b w i : ℕ} (clk : Clock f o)
variable {t : ℝ}

omit [Nonempty A] [Fintype A] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSingletonClass A] [MeasurableSpace A] in
include ho q in
theorem spell (n : ℕ) (x : Path A) :
    (Pulse.word f (block 0 n x)).value (Core.point f o (shift n x)) = Core.point f o x := by
  rw [evaluated (Pulse.insideU q _) (q.c.sub (q.member ho _)),Pulse.word,product_path]
  exact q.prefix_point ho n x

omit [Nonempty A] [Fintype A] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSingletonClass A] [MeasurableSpace A] in
include ho q in
theorem place (n h l : ℕ) (x : Path A) :
    let y := split n h l x
    (Pulse.word f y.1 * Pulse.word f y.2.1 * Pulse.word f y.2.2.1).value
      (Core.point f o y.2.2.2) = Core.point f o x := by
  have a := Pulse.insideU q (block 0 n x)
  have c := Pulse.insideU q (block 0 h (shift n x))
  have d := Pulse.insideU q (block 0 l (shift h (shift n x)))
  have hy := q.c.sub (q.member ho (shift l (shift h (shift n x))))
  have hz := q.c.sub (q.member ho (shift h (shift n x)))
  dsimp only [split]
  rw [Pulse.value_mul (Lift.regular _ d hy)
    (Lift.regular _ (Lift.forward_mul _ a c) (Pulse.value_in d hy)),spell (q := q) ho,
    Pulse.value_mul (Lift.regular _ c hz) (Lift.regular _ a (Pulse.value_in c hz)),
    spell (q := q) ho,spell (q := q) ho]

end Bearing
end CutOverlaps.Lorentz
end

/-! Change variables only for events insensitive to the discarded past. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
open Dictionary.MetricCode.Independent
variable {A : Type*} [MeasurableSpace A] {n h m : ℕ}

variable (μ ν : Measure (Path A)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [MeasurableSingletonClass A] [Fintype A]

omit [Fintype A] [MeasurableSingletonClass A] in
theorem rectangles {U : Set (Word A n × Word A h × Word A m × Path A)}
    (meas : MeasurableSet U)
    (same : ∀ a b c (x y : Path A), (∀ i, 0 ≤ i → x i = y i) →
      ((a,b,c,x) ∈ U ↔ (a,b,c,y) ∈ U)) :
    (glue n μ (glue h μ (glue m ν μ))).real (split n h m ⁻¹' U) =
    ((μ.map (block 0 n)).prod ((μ.map (block 0 h)).prod ((ν.map (block 0 m)).prod μ))).real U := by
  rw [←chain_law,←package_law,Measure.real,Measure.real,
    Measure.map_apply chain_meas (split_meas meas),Measure.map_apply package_meas meas]
  have eq : chain n h m ⁻¹' (split n h m ⁻¹' U) = package n h m ⁻¹' U := by
    ext v
    obtain ⟨a,b,c,d⟩ := split_chain n h m v
    let x := split n h m (chain n h m v)
    change (x.1,x.2.1,x.2.2.1,x.2.2.2) ∈ U ↔ package n h m v ∈ U
    unfold x
    rw [a,b,c]
    exact same _ _ _ _ _ d
  rw [eq]

omit [Fintype A] in
theorem atom_mass {u : Word A n} {T : Set (Word A h × Word A m × Path A)}
    (meas : MeasurableSet T)
    (same : ∀ b c (x y : Path A), (∀ i, 0 ≤ i → x i = y i) →
      ((b,c,x) ∈ T ↔ (b,c,y) ∈ T)) :
    (glue n μ (glue h μ (glue m ν μ))).real (split n h m ⁻¹' ({u} ×ˢ T)) =
    (μ.map (block 0 n)).real {u} * ((μ.map (block 0 h)).prod ((ν.map (block 0 m)).prod μ)).real T := by
  rw [rectangles μ ν ((measurableSet_singleton _).prod meas) (fun _ b c x y e =>
      and_congr Iff.rfl (same b c x y e)),Measure.real,Measure.prod_prod,ENNReal.toReal_mul]
  rfl

end Bearing
end CutOverlaps.Lorentz
end

/-! Read the randomized tests on a single path with a bounded number of independent cuts. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
open Angles
variable {A ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [FiniteDimensional ℝ E]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
  {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f} {ho : o ∈ Ω}
  {p : Process A} {e : OrthonormalBasis ι ℝ E} {α β L : ℝ} {k C M D : ℕ}
  {F G : Lift E} (m : Pulse.Marker q e p α β k C M)
local notation "K₀" => range (Core.point f o)
local notation "J₀" => Word A m.m
local notation "μ₀" => m.ν.map (block 0 m.m)

variable [MeasurableSpace E] [BorelSpace E] {N R : ℕ} {T : Finset (Core.UnitVector E)}
local notation "d₀" => q.readings ho N T
variable {b w i : ℕ} {clk : Clock f o}
variable {t : ℝ}

variable {s : Core.Samples q o} {j l z : ℕ}
variable (r : Stage ho e p N T s clk k j l z β)
local notation "V₀" => Word A r.m.m
local notation "ν₀" => r.m.ν.map (block 0 r.m.m)
local notation "W₀" => Word A r.h
local notation "π₀" => p.law.map (block 0 r.h)
local notation "P₀" => Measure.prod π₀ (Measure.prod ν₀ p.law)

open Cells Dictionary.MetricCode Dictionary.MetricCode.Independent Step
variable {n : ℕ}

def Stage.trial (n : ℕ) :=
  glue n p.law (glue r.h p.law (glue r.m.m r.m.ν p.law))

omit [Nonempty ι] in
theorem Stage.woven (n : ℕ) : Woven p (k+3) (r.trial n) :=
  .join n (.source _) (.join r.h (.source _) (.join _ r.m.woven (.source _)))

omit [Nonempty ι] in
theorem Stage.covers (n : ℕ) : covers (words A n) p.law (r.trial n) := by
  letI := r.m.woven.prob
  exact first_cover p n _

def Stage.test (n : ℕ) (G : Lift E) (i b : ℕ) : Set (Path A) :=
  split n r.h r.m.m ⁻¹' {x | x.2 ∈ r.ballot (Pulse.word f x.1) G i b}

theorem test_meas {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [Countable Y] [MeasurableSingletonClass Y]
    {g : X → Y × Z} (ms : Measurable g) (B : Y → Set Z) (mh : ∀ y, MeasurableSet (B y)) :
    MeasurableSet (g ⁻¹' {x | x.2 ∈ B x.1}) := ms (sections fun y => mh y)

omit [Nonempty ι] in
theorem Stage.meas : MeasurableSet (r.test n G i b) :=
  test_meas (g := split n r.h r.m.m) split_meas
    (fun u => r.ballot (Pulse.word f u) G i b)
    fun u => r.ballot_meas (F := Pulse.word f u) (G := G) (i := i) (b := b) (Pulse.insideU q u)

omit [Nonempty ι] in
theorem Stage.stable (u : W₀) (v : V₀) (x y : Path A) (eq : ∀ t, 0 ≤ t → x t = y t) :
    (u,v,x) ∈ r.ballot F G i b ↔ (u,v,y) ∈ r.ballot F G i b := by
  have h : Core.point f o x = Core.point f o y := Core.future _ _ eq
  refine and_congr Iff.rfl (and_congr ?_ (not_congr ?_))
  · change (F*Pulse.word f u*Pulse.word f v).value (Core.point f o x) ∈
      balls (N := N) ho r.m T (G*Pulse.word f u) i b r.w r.t v ↔ _
    rw [h]
    rfl
  have e : (⟨_,q.member ho x⟩ : ↥q.I) = ⟨_,q.member ho y⟩ := Subtype.ext h
  change v ∈ marked r.m ⟨_,q.member ho x⟩ ↔ _
  rw [e]
  rfl

end Bearing
end CutOverlaps.Lorentz
end

/-! Conditioning on a complete first spelling factors out its exact mass. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
open Angles
variable {A ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [FiniteDimensional ℝ E]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
  {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f} {ho : o ∈ Ω}
  {p : Process A} {e : OrthonormalBasis ι ℝ E} {α β L : ℝ} {k C M D : ℕ}
  {F G : Lift E} (m : Pulse.Marker q e p α β k C M)
local notation "K₀" => range (Core.point f o)
local notation "J₀" => Word A m.m
local notation "μ₀" => m.ν.map (block 0 m.m)

variable [MeasurableSpace E] [BorelSpace E] {N R : ℕ} {T : Finset (Core.UnitVector E)}
local notation "d₀" => q.readings ho N T
variable {b w i : ℕ} {clk : Clock f o}
variable {t : ℝ}

variable {s : Core.Samples q o} {j l z : ℕ}
variable (r : Stage ho e p N T s clk k j l z β)
local notation "V₀" => Word A r.m.m
local notation "ν₀" => r.m.ν.map (block 0 r.m.m)
local notation "W₀" => Word A r.h
local notation "π₀" => p.law.map (block 0 r.h)
local notation "P₀" => Measure.prod π₀ (Measure.prod ν₀ p.law)

open Cells Dictionary.MetricCode Dictionary.MetricCode.Independent Step
variable {n : ℕ}

omit [Nonempty ι] in
theorem Stage.marginal (x : Path A) :
    (r.trial n).real ((words A n).atPoint x) = (p.law.map (block 0 n)).real {block 0 n x} := by
  letI := r.m.woven.prob
  letI : IsProbabilityMeasure π₀ :=
    Measure.isProbabilityMeasure_map (measurable_block _ _).aemeasurable
  have eq : (words A n).atPoint x =
      split n r.h r.m.m ⁻¹' ({block 0 n x} ×ˢ (univ : Set (W₀ × V₀ × Path A))) :=
    Set.ext fun _ => ⟨fun h => ⟨h,trivial⟩,fun h => h.1⟩
  rw [eq,Stage.trial,atom_mass p.law r.m.ν MeasurableSet.univ (fun _ _ _ _ _ => Iff.rfl),
    probReal_univ,mul_one]

omit [Nonempty ι] in
theorem Stage.mass (x : Path A) :
    (r.trial n).real (r.test n G i b ∩ (words A n).atPoint x) =
      (r.trial n).real ((words A n).atPoint x) *
      (P₀).real (r.ballot (Pulse.word f (block 0 n x)) G i b) := by
  letI := r.m.woven.prob
  have eq : r.test n G i b ∩ (words A n).atPoint x =
      split n r.h r.m.m ⁻¹' ({block 0 n x} ×ˢ r.ballot (Pulse.word f (block 0 n x)) G i b) := by
    ext y
    let p := split n r.h r.m.m y
    change p.2 ∈ r.ballot (Pulse.word f p.1) G i b ∧ p.1 = block 0 n x ↔
      p.1 = block 0 n x ∧ p.2 ∈ r.ballot (Pulse.word f (block 0 n x)) G i b
    exact ⟨fun h => ⟨h.2,by rw [←h.2]; exact h.1⟩,fun h => ⟨by rw [h.1]; exact h.2,h.1⟩⟩
  rw [eq,r.marginal]
  exact atom_mass p.law r.m.ν
    (r.ballot_meas (i := i) (b := b) (G := G) (Pulse.insideU q (block 0 n x)))
    (r.stable (F := Pulse.word f (block 0 n x)) (G := G) (i := i) (b := b))

end Bearing
end CutOverlaps.Lorentz
end

/-! Apart from one common bit, only the following two spellings and a spatial event are read. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
open Angles
variable {A ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [FiniteDimensional ℝ E]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
  {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f} {ho : o ∈ Ω}
  {p : Process A} {e : OrthonormalBasis ι ℝ E} {α β L : ℝ} {k C M D : ℕ}
  {F G : Lift E} (m : Pulse.Marker q e p α β k C M)
local notation "K₀" => range (Core.point f o)
local notation "J₀" => Word A m.m
local notation "μ₀" => m.ν.map (block 0 m.m)

variable [MeasurableSpace E] [BorelSpace E] {N R : ℕ} {T : Finset (Core.UnitVector E)}
local notation "d₀" => q.readings ho N T
variable {b w i : ℕ} {clk : Clock f o}
variable {t : ℝ}

variable {s : Core.Samples q o} {j l z : ℕ}
variable (r : Stage ho e p N T s clk k j l z β)
local notation "V₀" => Word A r.m.m
local notation "ν₀" => r.m.ν.map (block 0 r.m.m)
local notation "W₀" => Word A r.h
local notation "π₀" => p.law.map (block 0 r.h)
local notation "P₀" => Measure.prod π₀ (Measure.prod ν₀ p.law)

open Cells Dictionary.MetricCode Dictionary.MetricCode.Independent Step
variable {n : ℕ}

def Stage.allowed (n : ℕ) : Set (Path A) :=
  split n r.h r.m.m ⁻¹' {x | x.2.1 ∈ r.accepts ∧ x.2.2 ∉ (alarm ho r.m).mark}

omit [Nonempty ι] in
theorem Stage.allowed_meas : MeasurableSet (r.allowed n) := by
  unfold Stage.allowed
  apply split_meas
  exact ((toFinite r.accepts).measurableSet.preimage (measurable_fst.comp measurable_snd)).inter
    ((alarm_meas ho r.m).compl.preimage (measurable_snd.comp measurable_snd))

def Stage.target (G : Lift E) (i b : ℕ) (u : W₀) (v : V₀) :=
  balls (N := N) ho r.m T (G * Pulse.word f u) i b r.w r.t v

omit [Nonempty ι] in
theorem Stage.target_meas (u : W₀) (v : V₀) : MeasurableSet (r.target G i b u v) :=
  (balls_open (N := N) (T := T) (G := G * Pulse.word f u) (i := i) (b := b) (w := r.w)
    (t := r.t) ho r.m v).measurableSet

omit [Nonempty ι] in
theorem Stage.readout (x : Path A) :
    x ∈ r.test n G i b ↔ x ∈ r.allowed n ∧ Core.point f o x ∈ r.target G i b
      (split n r.h r.m.m x).2.1 (split n r.h r.m.m x).2.2.1 := by
  have h := place (q := q) ho n r.h r.m.m x
  let y := split n r.h r.m.m x
  change y.2.1 ∈ r.accepts ∧
    (Pulse.word f y.1 * Pulse.word f y.2.1 * Pulse.word f y.2.2.1).value (Core.point f o y.2.2.2)
      ∈ r.target G i b y.2.1 y.2.2.1 ∧ y.2.2 ∉ (alarm ho r.m).mark ↔
    (y.2.1 ∈ r.accepts ∧ y.2.2 ∉ (alarm ho r.m).mark) ∧
      Core.point f o x ∈ r.target G i b y.2.1 y.2.2.1
  dsimp only at h
  rw [h]
  tauto

theorem flag_equal {X : Type*} [MeasurableSpace X] {S : Set X} (ms : MeasurableSet S)
    (x y : X) : y ∈ (flag S ms).atPoint x ↔ (y ∈ S ↔ x ∈ S) := by
  by_cases a : x ∈ S <;> simp [flag,a]

end Bearing
end CutOverlaps.Lorentz
end

/-! Finitely many scales can contain a nonzero distance at fixed initial length. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
open Angles
variable {A ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [FiniteDimensional ℝ E]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
  {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f} {ho : o ∈ Ω}
  {p : Process A} {e : OrthonormalBasis ι ℝ E} {α β L : ℝ} {k C M D : ℕ}
  {F G : Lift E} (m : Pulse.Marker q e p α β k C M)
local notation "K₀" => range (Core.point f o)
local notation "J₀" => Word A m.m
local notation "μ₀" => m.ν.map (block 0 m.m)

variable [MeasurableSpace E] [BorelSpace E] {N R : ℕ} {T : Finset (Core.UnitVector E)}
local notation "d₀" => q.readings ho N T
variable {b w i : ℕ} {clk : Clock f o}
variable {t : ℝ}

variable {s : Core.Samples q o} {j l z : ℕ}
variable (r : Stage ho e p N T s clk k j l z β)
local notation "V₀" => Word A r.m.m
local notation "ν₀" => r.m.ν.map (block 0 r.m.m)
local notation "W₀" => Word A r.h
local notation "π₀" => p.law.map (block 0 r.h)
local notation "P₀" => Measure.prod π₀ (Measure.prod ν₀ p.law)

open Cells Dictionary.MetricCode Dictionary.MetricCode.Independent Step
variable {n : ℕ}

theorem finite_levels {X : Type*} [Finite X] (d : X → ℝ) (l : ℕ) :
    ∃ U : ℕ, ∀ v b, annulus b l (d v) → b < U := by
  have h : ∀ᶠ b : ℕ in atTop, ∀ v, 0 < d v → period b < period l * d v := by
    rw [eventually_all]
    intro v
    by_cases hv : 0 < d v
    · exact (Ball.periods_zero.eventually (gt_mem_nhds (mul_pos (period_pos l) hv))).mono
        fun _ h _ => h
    exact Eventually.of_forall fun _ live => False.elim (hv live)
  obtain ⟨U,all⟩ := eventually_atTop.1 h
  exact ⟨U,fun v b a => lt_of_not_ge fun h => (all b h v a.pos).not_ge a.2⟩

def potential (f : A → Lift E) (o : E) (n b l : ℕ) :=
  ∃ u v : Word A n, annulus b l
    (Core.heightDiff (range (Core.point f o)) (Pulse.word f u) (Pulse.word f v))

omit [Nonempty ι] in
theorem Stage.finite (n : ℕ) :
    ∃ V : Cells E, ∀ i b, potential f o n (i+b) l → ∀ u : Word A n, ∀ v : W₀, ∀ w : V₀,
      V.refines (flag (r.target (Pulse.word f u) i b v w) (r.target_meas v w)) := by
  obtain ⟨U,all⟩ := finite_levels (fun x : Word A n × Word A n =>
    Core.heightDiff K₀ (Pulse.word f x.1) (Pulse.word f x.2)) l
  let X := Fin U × Fin U × Word A n × W₀ × V₀
  let y (x : X) : Cells E :=
    flag (r.target (Pulse.word f x.2.2.1) x.1 x.2.1 x.2.2.2.1 x.2.2.2.2)
      (r.target_meas _ _)
  obtain ⟨V,hV⟩ := Observation.common_reading y Finset.univ
  refine ⟨V,?_⟩
  rintro i b ⟨c,d,h⟩ u v w
  have top := all (c,d) (i+b) h
  exact hV (⟨i,by omega⟩,⟨b,by omega⟩,u,v,w) (Finset.mem_univ _)

end Bearing
end CutOverlaps.Lorentz
end

/-! One finite observation for every relevant pair and scale. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
open Angles
variable {A ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [FiniteDimensional ℝ E]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
  {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f} {ho : o ∈ Ω}
  {p : Process A} {e : OrthonormalBasis ι ℝ E} {α β L : ℝ} {k C M D : ℕ}
  {F G : Lift E} (m : Pulse.Marker q e p α β k C M)
local notation "K₀" => range (Core.point f o)
local notation "J₀" => Word A m.m
local notation "μ₀" => m.ν.map (block 0 m.m)

variable [MeasurableSpace E] [BorelSpace E] {N R : ℕ} {T : Finset (Core.UnitVector E)}
local notation "d₀" => q.readings ho N T
variable {b w i : ℕ} {clk : Clock f o}
variable {t : ℝ}

variable {s : Core.Samples q o} {j l z : ℕ}
variable (r : Stage ho e p N T s clk k j l z β)
local notation "V₀" => Word A r.m.m
local notation "ν₀" => r.m.ν.map (block 0 r.m.m)
local notation "W₀" => Word A r.h
local notation "π₀" => p.law.map (block 0 r.h)
local notation "P₀" => Measure.prod π₀ (Measure.prod ν₀ p.law)

open Cells Dictionary.MetricCode Dictionary.MetricCode.Independent Step
variable {n : ℕ}

def Stage.reads (n : ℕ) (O : Cells (Path A)) :=
  ∀ i b, potential f o n (i+b) l → ∀ u : Word A n,
    O.refines (flag (r.test n (Pulse.word f u) i b) (r.meas))

omit [Nonempty ι] in
theorem Stage.monitor (n : ℕ) :
    ∃ O, Core.visible (q.source ho) n (r.h+r.m.m) O ∧ r.reads n O := by
  obtain ⟨V,all⟩ := r.finite n
  let B := Grid.moved (words A (r.h+r.m.m)) n
  let S := (B.pair ((q.source ho).read V)).pair (flag (r.allowed n) r.allowed_meas)
  refine ⟨S,⟨V,r.allowed n,r.allowed_meas,fun _ => Subset.rfl⟩,?_⟩
  rintro i b pot u x y ⟨⟨words,seen⟩,flagged⟩
  obtain ⟨h,m⟩ := blocks_together (n := n) (h := r.h) (m := r.m.m) x y words
  rw [flag_equal,r.readout,r.readout,h,m]
  refine and_congr ((flag_equal _ _ _).mp flagged) ?_
  apply (flag_equal _ _ _).mp
  exact all i b pot u _ _ (Core.point f o x) seen

end Bearing
end CutOverlaps.Lorentz
end
