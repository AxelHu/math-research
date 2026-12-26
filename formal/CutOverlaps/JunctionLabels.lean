import CutOverlaps.JunctionSignal
import CutOverlaps.JunctionSlices

/-! A deterministic decomposition of the observed gap and its three connecting words. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Collect
open Bridge
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    {p : Law A} {ε δ : ℝ} {n b g : ℕ}
open Aim Flight Similarities Layer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {W : Submodule ℝ E} {j k : ℕ} {C : ℝ} {q : Tag A}

def span (b g : ℕ) := b+(g+(b+(g+b)))

def tag (n b g : ℕ) (x : Path A) : Tag A :=
  (chunk b (shift n x),chunk b (shift (↑(n+(b+g))) x),
    chunk b (shift (↑(n+(b+g+(b+g)))) x))

def observed [FiniteDimensional ℝ E] (S : Similarities A E) (W : Submodule ℝ E) (n k : ℕ) (x : Path A) :=
  (chunk k (shift n x), S.project W x)

omit [MeasurableSpace A] in
theorem observed_letters {x y : Path A} (hw : block n k x = block n k y) :
    chunk k (shift n x) = chunk k (shift n y) := by
  refine congrArg List.ofFn (funext fun i => ?_)
  simpa [shift,block,add_comm] using congrFun hw i

theorem assemble (S : Similarities A E) (n b g : ℕ) (x : Path A) :
    let z := data S n b g x
    (tag n b g x).fill (List.ofFn z.2.1) (List.ofFn z.2.2.1) =
      chunk (span b g) (shift n x) := by
  simp only [data,step,tag,Tag.fill,Tag.early,Tag.pilot,span,chunk_add,←Relay.chunk_eq,
    Nat.cast_add,shift_add,Function.comp_apply,List.append_assoc]

theorem terminal (S : Similarities A E) (n b g : ℕ) (x : Path A) :
    (data S n b g x).2.2.2 = S.Y (shift (↑(n+span b g)) x) := by
  simp only [data,step,span,Nat.cast_add,shift_add,Function.comp_apply]

theorem scene [FiniteDimensional ℝ E] (S : Similarities A E) (W : Submodule ℝ E) (n k : ℕ) (x : Path A) :
    observed S W n k x =
      (chunk k (shift n x),proj W (points S.f (List.ofFn (block 0 n x) ++ chunk k (shift n x))
        (S.Y (shift (↑(n+k)) x)))) := by
  rw [observed,project,←Relay.chunk_eq,←chunk_add,S.code.iterate x (n+k)]

end CutOverlaps.History.Junction.Collect
end

/-! The fee is exactly the cost in the comparison experiment. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Collect
open Bridge
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    {p : Law A} {ε δ : ℝ} {n b g : ℕ}
open Aim Flight Similarities Layer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {W : Submodule ℝ E} {j k : ℕ} {C : ℝ} {q : Tag A}
variable [Countable A] [MeasurableSingletonClass A] [FiniteDimensional ℝ E] [BorelSpace E]
    {U : Set (Signal.SeenPoint A E)} {r : List A} {M : Finset (List A)}
    {ν : Measure (Word A g)} [IsProbabilityMeasure ν]

theorem measured [Countable X] [MeasurableSingletonClass X] {U : Set (X × Y)}
    (m : ∀ x, MeasurableSet {y | (x,y) ∈ U}) : MeasurableSet U := by
  have eq : U = ⋃ x : X, ({x}:Set X) ×ˢ {y | (x,y) ∈ U} := by
    ext z
    simp
  rw [eq]
  exact MeasurableSet.iUnion (fun x => (measurableSet_singleton x).prod (m x))

omit [BorelSpace E] in
def bill (S : Similarities A E) (W : Submodule ℝ E) (j : ℕ) (r : List A)
    (q : Tag A) (U : Set (Signal.SeenPoint A E)) (g : ℕ) : Set (Pair A E g) :=
  {z | let G := q.fill (List.ofFn z.1) (List.ofFn z.2.1)
       spanCost S G ≤ Flight.level j ∧ (G,proj W (points S.f (r++G) z.2.2)) ∈ U}

theorem bill_m (m : Signal.readable U) : MeasurableSet (bill S W j r q U g) := by
  apply measured
  intro a
  apply measured
  intro b
  let G := q.fill (List.ofFn a) (List.ofFn b)
  have mp : Measurable (fun x => points S.f (r++G) x) := by
    simp_rw [← Trip.product_apply]
    exact (Trip.product S.f _).continuous_of_finiteDimensional.measurable
  exact (MeasurableSet.const (spanCost S G ≤ Flight.level j)).inter (((proj W).continuous.measurable.comp mp) (m G))

theorem exact_fee (m : Signal.readable U) :
    (trial p S ν).real (bill S W j r q U g) = Signal.fee p ν S W j r q U := by
  have mB := bill_m (S:=S) (W:=W) (j:=j) (r:=r) (q:=q) (g:=g) m
  rw [trial,section_cost mB,source, integral_map (measurable_block _ _).aemeasurable
    (row_m mB).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  have mv : MeasurableSet (row (bill S W j r q U g) (block 0 g x)) := measurable_prodMk_left mB
  rw [section_cost mv,Signal.row]
  apply integral_congr_ae
  filter_upwards with y
  have my : MeasurableSet (row (row (bill S W j r q U g) (block 0 g x)) y) := measurable_prodMk_left mv
  rw [Similarities.measure,map_measureReal_apply S.measurable my,Signal.lossEvent,Relay.chunk_eq]
  rfl

end CutOverlaps.History.Junction.Collect
end

/-! A single cost ceiling for the entire observed gap. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Collect
open Bridge
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    {p : Law A} {ε δ : ℝ} {n b g : ℕ}
open Aim Flight Similarities Layer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {W : Submodule ℝ E} {j k : ℕ} {C : ℝ} {q : Tag A}
variable [Countable A] [MeasurableSingletonClass A] {M : Finset (List A)}

def box (M : Finset (List A)) := M ×ˢ (M ×ˢ M)

def off (C : ℝ) (k : ℕ) := ⌈C*k/Real.log 4⌉₊

def gate (S : Similarities A E) (b g : ℕ) (C : ℝ) (M : Finset (List A))
    (n : ℕ) : Set (Path A) :=
  {x | tag n b g x ∈ box M ∧ front S (span b g) (shift n x) ≤ C * span b g}

theorem gate_m : MeasurableSet (gate S b g C M n) := by
  have m (t : ℕ) : MeasurableSet {x : Path A | chunk b (shift t x) ∈ M} :=
    (measurable_shift _) (chunk_m b (fun z => z ∈ M))
  have one : MeasurableSet {x | tag n b g x ∈ box M} := by
    simp only [tag,box,Finset.mem_product]
    exact (m _).inter ((m _).inter (m _))
  exact one.inter (measurableSet_le ((front_m S _).comp (measurable_shift _)) measurable_const)

omit [Countable A] [MeasurableSingletonClass A] in
theorem gate_price {x : Path A} (hx : x ∈ gate S b g C M n) (hj : off C (span b g) ≤ j) :
    spanCost S (chunk (span b g) (shift n x)) ≤ Flight.level j := by
  have l := Real.log_pos (by norm_num : (1:ℝ)<4)
  apply hx.2.trans
  rw [Flight.level,← div_le_iff₀ l]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hj)

theorem prepare (data : IntegrableWords p S) (pe : 0 < ε) :
    ∃ b : ℕ, ∃ C : ℝ, ∃ M : Finset (List A), Gap p b ε ∧ 0 < C ∧
      ∀ n g : ℕ, p.μ.real (gate S b g C M n)ᶜ ≤ 4 * ε := by
  obtain ⟨b,gap⟩ := (beta data.trivial data.positive pe).exists
  obtain ⟨C,pc,cost⟩ := Relay.modest data pe
  obtain ⟨M,small⟩ := finite_values (μ:=p.μ) (measurable_block 0 b) pe
  let R := M.image List.ofFn
  let miss (t : ℕ) := {x : Path A | chunk b (shift t x) ∉ R}
  have fail (t : ℕ) : p.μ.real (miss t) ≤ ε := by
    have m : MeasurableSet {x : Path A | chunk b x ∉ R} := chunk_m b (fun z => z ∉ R)
    change p.μ.real (shift t ⁻¹' {x : Path A | chunk b x ∉ R}) ≤ ε
    rw [measureReal_def,(p.moves t).measure_preimage m.nullMeasurableSet]
    apply (measureReal_mono ?_).trans small
    intro x h hx
    exact h ((Relay.chunk_eq x b).symm ▸ Finset.mem_image_of_mem List.ofFn hx)
  refine ⟨b,C,R,gap,pc,fun n g => ?_⟩
  let H := {x : Path A | C*span b g < front S (span b g) x}
  have mH : MeasurableSet H := measurableSet_lt measurable_const (front_m S _)
  have high : p.μ.real (shift n ⁻¹' H) ≤ ε := by
    rw [measureReal_def,(p.moves n).measure_preimage mH.nullMeasurableSet]
    exact cost _
  let r := n+(b+g)
  let t := n+(b+g+(b+g))
  have sub : (gate S b g C R n)ᶜ ⊆ (miss n ∪ (miss r ∪ miss t)) ∪ (shift n ⁻¹' H) := by
    intro x
    simp only [gate,tag,box,Finset.mem_product,mem_compl_iff,mem_setOf_eq,
      mem_union,miss,mem_preimage,H,r,t,not_and_or,not_le]
    exact id
  apply (measureReal_mono sub).trans
  refine (measureReal_union_le _ _).trans ?_
  have u := (measureReal_union_le (miss n) (miss r ∪ miss t) (μ:=p.μ)).trans
    (add_le_add (fail n) ((measureReal_union_le _ _).trans (add_le_add (fail r) (fail t))))
  linarith only [u,high]

end CutOverlaps.History.Junction.Collect
end

/-! A retained set of words with uniformly large surviving rows. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Collect
open Bridge
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    {p : Law A} {ε δ : ℝ} {n b g : ℕ}
open Aim Flight Similarities Layer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {W : Submodule ℝ E} {j k : ℕ} {C : ℝ} {q : Tag A}
variable {M : Finset (List A)} {G F : Set (Word A n)}
    {ν : Measure (Word A g)} [IsProbabilityMeasure ν]
    {ρ : Measure (Path A)} [IsFiniteMeasure ρ]
variable [Countable A] [MeasurableSingletonClass A]

def balance (p : Law A) (ξ : Measure (Path A)) (F : Set (Word A n)) :=
  ∀ v ∈ F, Bridge.mass p v ≤ 2 * ξ.real {x | block 0 n x = v}

theorem choose_rows (r : Raw p S n b ν ε ρ) (fin : G.Finite)
    (full : p.μ.real {x | block 0 n x ∉ G} ≤ ε)
    (short : p.μ.real (gate S b g C M n)ᶜ ≤ 4 * ε) :
    ∃ F : Set (Word A n), F ⊆ G ∧
      1 - 226*ε ≤ (ρ.restrict (gate S b g C M n)).real (block 0 n ⁻¹' F) ∧
      balance p (ρ.restrict (gate S b g C M n)) F := by
  let T := gate S b g C M n
  let α := (ρ.restrict T).map (block 0 n)
  have dom : α ≤ source p n :=
    (Measure.map_mono Measure.restrict_le_self (measurable_block _ _)).trans r.marginal
  have loss := scaled r.orig Tᶜ
  have mg := fin.measurableSet
  have miss : α.real Gᶜ ≤ ε := by
    apply (real_le dom _).trans
    rw [source,map_measureReal_apply (measurable_block _ _) mg.compl]
    exact full
  have high : 1 - 113*ε ≤ α.real G := by
    have total : α.real univ = ρ.real T := by
      rw [show α = (ρ.restrict T).map (block 0 n) from rfl,
        map_measureReal_apply (measurable_block _ _) MeasurableSet.univ,
        preimage_univ,measureReal_restrict_apply_univ]
    rw [measureReal_compl mg,total] at miss
    rw [measureReal_compl (show MeasurableSet T from gate_m)] at loss
    change p.μ.real Tᶜ ≤ _ at short
    linarith only [loss,short,r.high,miss]
  obtain ⟨F,sub,mass,low⟩ := keep dom fin high
  unfold α at mass low
  rw [map_measureReal_apply (measurable_block _ _) (fin.subset sub).measurableSet] at mass
  refine ⟨F,sub,by linarith only [mass],fun v hv => ?_⟩
  have l := low v hv
  rw [source,map_measureReal_apply (measurable_block _ _) (measurableSet_singleton _),
    map_measureReal_apply (measurable_block _ _) (measurableSet_singleton _)] at l
  exact l

end CutOverlaps.History.Junction.Collect
end

/-! Transfer one readable test on a fixed word back to actual paths. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Collect
open Bridge
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    {p : Law A} {ε δ : ℝ} {n b g : ℕ}
open Aim Flight Similarities Layer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {W : Submodule ℝ E} {j k : ℕ} {C : ℝ} {q : Tag A}
variable [Countable A] [MeasurableSingletonClass A] [FiniteDimensional ℝ E] [BorelSpace E]
    {U : Set (Signal.SeenPoint A E)} {r : List A} {M : Finset (List A)}
    {ν : Measure (Word A g)} [IsProbabilityMeasure ν]

variable {ρ : Measure (Path A)} [IsFiniteMeasure ρ]

theorem pay (raw : Raw p S n b ν ε ρ) (v : Word A n) (W : Submodule ℝ E)
    (hj : off C (span b g) ≤ j) (m : Signal.readable U)
    (hd : ∀ q ∈ box M, Signal.fee p ν S W j (List.ofFn v) q U ≤ δ) :
    ρ.real (({x | block 0 n x = v} ∩ (observed S W n (span b g) ⁻¹' U)) ∩ gate S b g C M n)
      ≤ (box M).card * (Bridge.mass p v * δ) := by
  let B (q : Tag A) := ({v}:Set (Word A n)) ×ˢ bill S W j (List.ofFn v) q U g
  let T (q : Tag A) := data S n b g ⁻¹' B q
  have sub : ({x | block 0 n x = v} ∩ (observed S W n (span b g) ⁻¹' U)) ∩ gate S b g C M n
      ⊆ ⋃ q ∈ box M, T q := by
    rintro x ⟨⟨hv,hx⟩,ok⟩
    refine mem_iUnion₂.mpr ⟨tag n b g x,ok.1,hv,?_⟩
    simp only [bill,mem_setOf_eq,assemble,terminal]
    refine ⟨gate_price ok hj,?_⟩
    rw [←show block 0 n x = v from hv,←scene]
    exact hx
  apply (measureReal_mono sub (measure_ne_top ρ _)).trans
  apply (measureReal_biUnion_finset_le _ T).trans
  rw [←nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro q hq
  have mb : MeasurableSet (B q) := (measurableSet_singleton _).prod (bill_m m)
  unfold T
  rw [←map_measureReal_apply (data_m S n b g) mb]
  apply (real_le raw.aux (B q)).trans
  unfold B
  rw [measureReal_prod_prod,exact_fee m,source,map_measureReal_apply
    (measurable_block _ _) (measurableSet_singleton _)]
  exact mul_le_mul_of_nonneg_left (hd q hq) measureReal_nonneg

end CutOverlaps.History.Junction.Collect
end

/-! A common restriction preserving conditional rows and both dominations. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Collect
open Bridge
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    {p : Law A} {ε δ : ℝ} {n b g : ℕ}
open Aim Flight Similarities Layer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {W : Submodule ℝ E} {j k : ℕ} {C : ℝ} {q : Tag A}
variable {M : Finset (List A)} {G F : Set (Word A n)}
    {ν : Measure (Word A g)} [IsProbabilityMeasure ν]
    {ρ : Measure (Path A)} [IsFiniteMeasure ρ]
variable [Countable A] [MeasurableSingletonClass A]
variable {ζ : ℝ} [FiniteDimensional ℝ E] [BorelSpace E]

structure Fund (p : Law A) (S : Similarities A E) (W : Submodule ℝ E)
    (b : ℕ) (ν : Measure (Word A g)) (M : Finset (List A)) (C ζ : ℝ)
    (F : Set (Word A n)) (σ : Measure (Path A)) : Prop where
  high : 1-ζ ≤ σ.real univ
  dom : σ ≤ (16 : ℝ≥0∞) • p.μ
  word : σ.map (block 0 n) ≤ source p n
  supported : ∀ᵐ x ∂σ, block 0 n x ∈ F
  rows : balance p σ F
  costs : ∀ v ∈ F, ∀ j ≥ off C (span b g), ∀ U : Set (Signal.SeenPoint A E), Signal.readable U →
    ∀ δ : ℝ, (∀ q ∈ box M, Signal.fee p ν S W j (List.ofFn v) q U ≤ δ) →
      σ.real ({x | block 0 n x = v} ∩ (observed S W n (span b g) ⁻¹' U)) ≤
        (box M).card * (Bridge.mass p v * δ)

theorem fund (W : Submodule ℝ E) (r : Raw p S n b ν ε ρ) (fin : G.Finite)
    (full : p.μ.real {x | block 0 n x ∉ G} ≤ ε)
    (short : p.μ.real (gate S b g C M n)ᶜ ≤ 4 * ε) (le : 226*ε ≤ ζ) :
    ∃ F ⊆ G, ∃ σ, IsFiniteMeasure σ ∧ Fund p S W b ν M C ζ F σ := by
  obtain ⟨F,sub,mass,low⟩ := choose_rows r fin full short
  let T := gate S b g C M n
  let B := block 0 n ⁻¹' F
  have mf : MeasurableSet B := measurable_block 0 n (fin.subset sub).measurableSet
  let σ := (ρ.restrict T).restrict B
  have l : σ ≤ ρ.restrict T := Measure.restrict_le_self
  have ll : σ ≤ ρ := l.trans Measure.restrict_le_self
  refine ⟨F,sub,σ,inferInstance,?_,ll.trans r.orig,
    (Measure.map_mono ll (measurable_block _ _)).trans r.marginal,ae_restrict_mem mf,?_,?_⟩
  · unfold σ
    rw [measureReal_restrict_apply_univ]
    exact (sub_le_sub_left le 1).trans mass
  · intro v hv
    apply (low v hv).trans_eq
    unfold σ
    have h : {x | block 0 n x = v} ⊆ B := by
      intro x e
      change block 0 n x ∈ F
      rwa [show block 0 n x = v from e]
    rw [measureReal_restrict_apply' mf,inter_eq_self_of_subset_left h]
  intro v _ j hj U m δ cost
  apply (real_le l _).trans
  rw [measureReal_restrict_apply' (show MeasurableSet T from gate_m)]
  exact pay r v W hj m cost

end CutOverlaps.History.Junction.Collect
end

/-! Conditional testing estimates survive restriction and normalization simultaneously. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Collect
open Bridge
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    {p : Law A} {ε δ : ℝ} {n b g : ℕ}
open Aim Flight Similarities Layer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {W : Submodule ℝ E} {j k : ℕ} {C : ℝ} {q : Tag A}
variable {M : Finset (List A)} {G F : Set (Word A n)}
    {ν : Measure (Word A g)}
    {ρ : Measure (Path A)}
variable [MeasurableSingletonClass A]
variable {ζ : ℝ} [FiniteDimensional ℝ E]
variable {μ : Measure (Path A)} [IsProbabilityMeasure μ] {w : Path A → Word A n} {P : ℝ}

def testRate (M : Finset (List A)) (δ : ℝ) := 2 * (box M).card * δ

structure Label (p : Law A) (S : Similarities A E) (W : Submodule ℝ E)
    (b : ℕ) (ν : Measure (Word A g)) (M : Finset (List A)) (C ζ : ℝ)
    (G : Set (Word A n)) (μ : Measure (Path A)) (w : Path A → Word A n) (P : ℝ) : Prop where
  m : Measurable w
  l : (Set.range w).Finite
  chosen : ∀ x, w x ∈ G
  agrees : w =ᵐ[μ] block 0 n
  dom : μ ≤ (128:ℝ≥0∞) • p.μ
  high : 1-ζ ≤ P
  word : (ENNReal.ofReal P • μ).map w ≤ source p n
  rows : ∀ v ∈ Set.range w, Bridge.mass p v ≤ 2 * μ.real {x | w x = v}
  costs : ∀ v ∈ Set.range w, ∀ j ≥ off C (span b g),
    ∀ U : Set (Signal.SeenPoint A E), Signal.readable U →
    ∀ δ : ℝ, 0 ≤ δ → (∀ q ∈ box M, Signal.fee p ν S W j (List.ofFn v) q U ≤ δ) →
      μ.real ({x | w x = v} ∩ (observed S W n (span b g) ⁻¹' U)) ≤
        testRate M δ * μ.real {x | w x = v}

omit [MeasurableSingletonClass A] [IsProbabilityMeasure μ] in
theorem row_eq (ae : w =ᵐ[μ] block 0 n) (v : Word A n) :
    μ.real {x | w x = v} = μ.real {x | block 0 n x = v} := by
  unfold Measure.real
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [ae] with x hx
  exact congrArg (fun y => y = v) hx

theorem label_of_fund (f : Fund p S W b ν M C ζ F ρ) (fin : G.Finite) (sub : F ⊆ G)
    (lo : 1/2 ≤ P) (eq : ENNReal.ofReal P • μ = ρ) :
    ∃ w, Label p S W b ν M C ζ G μ w P := by
  have pp : 0 < P := by linarith only [lo]
  have e : ρ.real univ = P := by rw [scale_real pp.le eq,probReal_univ,mul_one]
  have up : P ≤ 1 := by
    have hi := real_le f.word univ
    rwa [map_measureReal_apply (measurable_block _ _) MeasurableSet.univ,preimage_univ,
      e,probReal_univ] at hi
  have mf := (fin.subset sub).measurableSet
  let B := block 0 n ⁻¹' F
  have mb : MeasurableSet B := measurable_block 0 n mf
  have live : ∀ᵐ x ∂μ, x ∈ B := by
    have h := f.supported
    rw [←eq] at h
    exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr pp).ne').mp h
  obtain ⟨x₀,h₀⟩ := live.exists
  let w := B.piecewise (block 0 n) (fun _ => block 0 n x₀)
  have ran : Set.range w ⊆ F := by
    rintro _ ⟨x,rfl⟩
    by_cases hx : x ∈ B
    · rwa [show w x = _ from piecewise_eq_of_mem _ _ _ hx]
    rw [show w x = _ from piecewise_eq_of_notMem _ _ _ hx]
    exact h₀
  have ae : w =ᵐ[μ] block 0 n := live.mono (fun _ h => piecewise_eq_of_mem _ _ _ h)
  refine ⟨w,(measurable_block _ _).piecewise mb measurable_const,
    fin.subset (ran.trans sub),fun x => sub (ran (mem_range_self x)),ae,scale_dom lo eq f.dom,
    f.high.trans_eq e,?_,?_,?_⟩
  · rw [Measure.map_smul,Measure.map_congr ae,←Measure.map_smul,eq]
    exact f.word
  · intro v hv
    rw [row_eq ae]
    have l := f.rows v (ran hv)
    rw [scale_real pp.le eq] at l
    exact l.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left measureReal_nonneg up)
      (by norm_num))
  intro v hv j hj U m δ pd cost
  let D := observed S W n (span b g) ⁻¹' U
  have same : μ.real ({x | w x = v} ∩ D) = μ.real ({x | block 0 n x = v} ∩ D) := by
    unfold Measure.real
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [ae] with x hx
    exact congrArg (fun y => y = v ∧ x ∈ D) hx
  rw [same,row_eq ae]
  apply (mul_le_mul_iff_right₀ pp).mp
  rw [←scale_real pp.le eq,mul_left_comm P,←scale_real pp.le eq]
  apply (f.costs v (ran hv) j hj U m δ cost).trans
  unfold testRate
  have t := mul_le_mul_of_nonneg_right (f.rows v (ran hv)) pd
  linarith only [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) (box M).card)]

end CutOverlaps.History.Junction.Collect
end

/-! A single finite-valued word on an actual sample with arbitrary loss tolerance. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Collect
open Bridge
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    {p : Law A} {ε δ : ℝ} {n b g : ℕ}
open Aim Flight Similarities Layer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {W : Submodule ℝ E} {j k : ℕ} {C : ℝ} {q : Tag A}
variable {M : Finset (List A)} {G F : Set (Word A n)}
    {ν : Measure (Word A g)} [IsProbabilityMeasure ν]
    {ρ : Measure (Path A)} [IsFiniteMeasure ρ]
variable [Countable A] [MeasurableSingletonClass A]
variable {ζ : ℝ} [FiniteDimensional ℝ E] [BorelSpace E]

theorem label (W : Submodule ℝ E) (gap : Gap p b ε)
    (dom : ν ≤ (16:ℝ≥0∞) • source p g)
    (fin : G.Finite) (full : p.μ.real {x | block 0 n x ∉ G} ≤ ε)
    (short : p.μ.real (gate S b g C M n)ᶜ ≤ 4 * ε) (le : 226*ε ≤ ζ) (sz : ζ < 1/2) :
    ∃ μ : Measure (Path A), IsProbabilityMeasure μ ∧
      ∃ (w : Path A → Word A n) (P : ℝ), Label p S W b ν M C ζ G μ w P := by
  obtain ⟨ρ,_,r⟩ := raw gap dom S n
  obtain ⟨F,sub,σ,_,f⟩ := fund W r fin full short le
  have lo : 1/2 ≤ σ.real univ := by linarith only [sz,f.high]
  obtain ⟨μ,pr,eq⟩ := scale lo
  obtain ⟨w,l⟩ := label_of_fund f fin sub lo eq
  exact ⟨μ,pr,w,_,l⟩

end CutOverlaps.History.Junction.Collect
end

/-! The lower atom estimate in bits, using the same finite set of source words. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Collect
open Bridge
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    {p : Law A} {ε δ : ℝ} {n b g : ℕ}
open Aim Flight Similarities Layer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {W : Submodule ℝ E} {j k : ℕ} {C : ℝ} {q : Tag A}
variable {ζ : ℝ} [FiniteDimensional ℝ E] [Countable A] [MeasurableSingletonClass A]
    {M : Finset (List A)} {G : Set (Word A n)} {ν : Measure (Word A g)}
    {μ : Measure (Path A)} {w : Path A → Word A n} {P : ℝ}

theorem floor_rate {B : ℝ} (pb : 0 < B) :
    ∃ L : ℕ, 0 < L ∧ ∀ n : ℕ, 2*Real.exp (B*n) ≤ (2:ℝ)^(L*(n+1)) := by
  have pl := Real.log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨L,le⟩ := exists_nat_gt (B/Real.log 2)
  have pos : 0 < L := by exact_mod_cast (div_pos pb pl).trans le
  have one : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L from pos)
  refine ⟨L,pos,fun n => ?_⟩
  rw [←Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by norm_num)
    (by positivity),Real.log_exp,Real.log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right one pl.le,
    mul_le_mul_of_nonneg_right ((div_lt_iff₀ pl).mp le).le (Nat.cast_nonneg (α:=ℝ) n)]

theorem Label.floor {B : ℝ} {L N : ℕ} {c : WordCode p S N}
    (l : Label p S W b ν M C ζ G μ w P) (pick : Flight.chosen c B ε G)
    (base : 2*Real.exp (B*n) ≤ (2:ℝ)^(L*(n+1))) :
    Ledger.floorMass μ (Ledger.labels l.m l.l id) (L*(n+1)) := by
  intro x _
  let r := μ.real {y | w y = w x}
  change 1 ≤ (2:ℝ)^(L*(n+1))*r
  have h := (pick.2.2 _ (l.chosen x)).2.trans (l.rows _ (mem_range_self x))
  have u : 1 ≤ (2*Real.exp (B*n))*r := by
    have a := mul_le_mul_of_nonneg_left h (Real.exp_pos (B*n)).le
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at a
    unfold r
    linarith only [a]
  exact u.trans (mul_le_mul_of_nonneg_right base measureReal_nonneg)

end CutOverlaps.History.Junction.Collect
end
