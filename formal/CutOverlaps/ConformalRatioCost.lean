import CutOverlaps.ConformalRatioChannel
import CutOverlaps.StepCredit

/-! A concrete visible arrow forces a positive information gain at the selected parent. The two continuations use the same terminal word. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology
namespace Pulse
variable {Ω : Set E} {f : A → Lift E} {o x y z : E} {j n m b l : ℕ}
open Motion Phase
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {a δ β : ℝ} {u D : ℕ}
variable [FiniteDimensional ℝ E]
variable {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
variable {γ κ : ℝ} {k N : ℕ}

open GroupGain.Prefix

theorem earn (q : Core Ω f) (hz : z ∈ q.I) (hy : y ∈ q.I)
    (p : Process A) (hp : p.Positive)
    (e : OrthonormalBasis ι ℝ E) (μ : Measure Y) [IsProbabilityMeasure μ]
    (S : Y → Motion E) (focus : Focus q ι k γ)
    (R₀ : Rotor E) (near : ∀ w, dist (S w).2 R₀ ≤ focus.r)
    (lo : focus.o ≤ u) (hi : u+focus.o ≤ N) (long : focus.o ≤ n+l)
    (P : Lift E) (hP : P.forward q.U)
    (B : Word A j) (hit : (word f B).scale (some z) ≤ period u)
    (base : Word A n) (t : Word A l) (hb : j+(n+l) ≤ b)
    (hκ : 0 < κ) (hγ : 0 < γ) (cap : γ ≤ 1)
    (good : p.good (n+l) κ B)
    (i : Word A n × Word A n)
    (test : Detector (Motion.Axes ι) (u+k))
    (gap : γ < |(∫ x, test.read (chart e R₀ (S x)) ∂μ) -
      (∫ x, test.read (chart e R₀ (S x) + rangeEdge e f P base B t z i) ∂μ)|) :
    Step.reward κ (γ/2) * p.law.real (cylinder 0 B) ≤
      Step.profit (μ.prod p.law)
        (channel e (P * word f base) (P * word f i.1) f S y b N)
        (R A Y (j+(n+l))) (univ ×ˢ cylinder 0 B) := by
  let F := P * word f base
  let G := P * word f i.1
  let Z := decoded e F G f S y b N
  let C := (F.offset G (aim f B base t z))⁻¹
  let read := fun U : Motion E => test.read (chart e R₀ (U*C))
  have visible := readable e F G f S y b N read
  have h := P.forward_mul hP (insideU q base)
  have g := P.forward_mul hP (insideU q i.1)
  have bound (v : Word A n) (w : Path A)
      (hw : w ∈ cylinder 0 B ∩ cylinder j (Fin.append v t)) (x : Y) :
      |read (Z (x,w)) - test.read (chart e R₀ (S x) +
        arrow e F G (aim f B base t z) (aim f B v t z))| ≤ γ/4 :=
    at_continuation q hz hy e focus test lo hi long R₀ _ (near x) h g hit
      (Fin.append base t) (Fin.append v t) hb hw (decode_ok e F G f S y b N (x,w))
  refine two_edges p μ _ hp hκ hγ cap B good (Fin.append base t) (Fin.append i.2 t)
    visible (fun _ => test.range _) _ _ gap ?_ (bound i.2)
  intro w hw x
  have a := bound base w hw x
  rw [arrow_self,add_zero] at a
  exact a

end Pulse

end CutOverlaps.Lorentz
end

/-! A crossing in a deficient layer has a paying selector for the actual derivative channel. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology
namespace Pulse
variable {Ω : Set E} {f : A → Lift E} {o x y z : E} {j n m b l : ℕ}
open Motion Phase
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {a δ β : ℝ} {u D : ℕ}
variable [FiniteDimensional ℝ E]
variable {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
variable {γ κ : ℝ} {k N : ℕ}

open GroupGain.Prefix Continuations
variable {η : ℝ}

abbrev rank (ι : Type*) [LinearOrder ι] [Fintype ι] := Fintype.card (Motion.Axes ι)
abbrev Tuning (q : Core Ω f) (ι : Type*) [LinearOrder ι] [Fintype ι] (η a : ℝ) (D : ℕ) :=
  Plan (rank ι) (Angles.boxes (Motion.Axes ι) 5) η (a/2^D) (bound q)

theorem levy (q : Core Ω f) (hz : z ∈ q.I) (hy : y ∈ q.I)
    (p : Process A) (hp : p.Positive)
    (e : OrthonormalBasis ι ℝ E) (μ : Measure Y) [IsProbabilityMeasure μ] (S : Y → Motion E)
    (offer : Offers q ι n a) (ha : 0 < a) (s : Tuning q ι η a D) (h : Focus q ι s.k s.γ)
    (R₀ : Rotor E) (near : ∀ w, dist (S w).2 R₀ ≤ h.r)
    (lo : h.o ≤ u) (hi : u+h.o ≤ N) (P : Lift E) (hI : P.forward q.I) (hU : P.forward q.U)
    (base : Word A n) (hb : j+1+(n+h.o) ≤ b) (hκ : 0 < κ)
    (w : Path A) (good : p.good (n+h.o) κ (block 0 (j+1) w))
    (poor : Hstep μ (fun x => chart e R₀ (S x)) s.k u ≤ ((rank ι:ℝ)-η)*s.k)
    (slow : Drop (speed f z w) D) (cross : Cross (speed f z w) s.β j u) :
    ∃ i : Word A n, Step.reward κ (s.γ/2) * p.law.real (cylinder 0 (block 0 (j+1) w)) ≤
      Step.profit (μ.prod p.law)
        (channel e (P * word f base) (P * word f i) f S y b N)
        (R A Y (j+1+(n+h.o))) (univ ×ˢ cylinder 0 (block 0 (j+1) w)) := by
  let B := block 0 (j+1) w
  let t : Word A h.o := Classical.arbitrary _
  have hit : (word f B).scale (some z) ≤ s.β * period u := cross.1
  have low : s.β * period u / 2^D ≤ (word f B).scale (some z) := by
    rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^D),mul_comm _ ((2:ℝ)^D)]
    exact cross.2.le.trans (slow j)
  have span (L : (Motion.Axes ι → ℝ) →ₗ[ℝ] ℝ) (i : Motion.Axes ι) :
      ∃ r, a/2^D*s.β*period u * |L (@Pi.single (Motion.Axes ι) (fun _ => ℝ) _ (fun a b => Classical.propDecidable (a = b)) i 1)| ≤ |L (rangeEdge e f P base B t z r)| := by
    rw [show a/2^D*s.β*period u = a*(s.β*period u/2^D) by ring]
    have hsingle : @Pi.single (Motion.Axes ι) (fun _ => ℝ) _
        (fun a b => Classical.propDecidable (a = b)) i 1 = axis i := by
      unfold axis
      congr 1
      exact Subsingleton.elim _ _
    rw [hsingle]
    exact range_low q hz e P hI base B t offer ha low L i
  obtain ⟨i,test,gap⟩ := s.needed (by positivity) μ (fun x => chart e R₀ (S x))
    (range_bound q hz e P hU base B t hit) span poor
  exact ⟨i.1,earn q hz hy p hp e μ S h R₀ near lo hi (Nat.le_add_left _ _)
    P hU B (hit.trans (mul_le_of_le_one_left (period_pos _).le s.ub)) base t hb
    hκ s.pg s.ug good i test gap⟩

end Pulse

end CutOverlaps.Lorentz
end

/-! Changing charts is cheap, without any pointwise hypothesis on the distribution of the rotation. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology
namespace Pulse
variable {Ω : Set E} {f : A → Lift E} {o x y z : E} {j n m b l : ℕ}
open Motion Phase
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {a δ β : ℝ} {u D : ℕ}
variable [FiniteDimensional ℝ E]
variable {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
variable {γ κ : ℝ} {k N : ℕ}

open GroupGain.Prefix Continuations
variable {η : ℝ}

open Cells Dictionary Dictionary.MetricCode

omit [Finite Y] [MeasurableSingletonClass Y] in
theorem comparison (μ : Measure Y) [IsFiniteMeasure μ] (X T R : Cells Y) :
    Cells.entropy μ univ X R ≤ Cells.entropy μ univ T R + Cells.entropy μ univ X (R.pair T) := by
  have h := cmi_le_entropy μ T X R
  rw [cmi_symm,cmi] at h
  exact (sub_le_iff_le_add.mp h)

def quant (ι : Type*) [Fintype ι] := (Fintype.card ι)^2+1

theorem quant_eq (ι : Type*) [Fintype ι] : (quant ι:ℝ) = Motion.factor ι := by
  simp [quant,Motion.factor]

def units (ι : Type*) [Fintype ι] [LinearOrder ι] := Natural.fee (Motion.Axes ι) (quant ι)

omit [FiniteDimensional ℝ E] in
theorem order (e : OrthonormalBasis ι ℝ E) (μ : Measure Y) [IsProbabilityMeasure μ]
    (S : Y → Motion E) (R₀ : Rotor E) (N : ℕ) :
    H μ (fun x => chart e R₀ (S x)) N ≤ Cells.entropy μ univ (record e N S) (blank _) + units ι := by
  letI : Nonempty Y := nonempty_of_isProbabilityMeasure μ
  have low := comparison μ (Angles.grid N fun x => chart e R₀ (S x)) (record e N S) (blank _)
  rw [pair_unit] at low
  refine low.trans (add_le_add le_rfl ?_)
  have close (x : Y) (_ : x ∈ (univ : Set Y)) (y : Y) (_ : y ∈ (univ : Set Y))
      (h : y ∈ (record e N S).atPoint x) (i : Motion.Axes ι) := by
    have bd := (chart_lipschitz e R₀ (S x) (S y)).trans (record_close e h)
    rw [←quant_eq] at bd
    have one := (norm_le_pi_norm (chart e R₀ (S x) - chart e R₀ (S y)) i).trans bd
    rw [Pi.sub_apply,Real.norm_eq_abs] at one
    exact Angles.neighbor (θ := 0) one
  simpa only [probReal_univ,one_mul] using Windows.box_price μ MeasurableSet.univ
    (fun x i => digit N 0 (chart e R₀ (S x) i)) (quant ι)
    (X := Angles.grid N fun x => chart e R₀ (S x)) (fun _ _ => Iff.rfl) close

end Pulse

end CutOverlaps.Lorentz
end

/-! Uniform constants in the derivative-channel inequality. The price is a sum over a fixed finite set of words. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology
namespace Pulse
variable {Ω : Set E} {f : A → Lift E} {o x y z : E} {j n m b l : ℕ}
open Motion Phase
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {a δ β : ℝ} {u D : ℕ}
variable [FiniteDimensional ℝ E]
variable {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
variable {γ κ : ℝ} {k N : ℕ}

open GroupGain.Prefix Continuations
variable {η : ℝ}

open Cells Dictionary Dictionary.MetricCode

def selection (e : OrthonormalBasis ι ℝ E) (P : Lift E) (f : A → Lift E)
    (S : Y → Motion E) (y : E) (base : Word A n) (b N : ℕ) (i : Word A n) :=
  channel e (P * word f base) (P * word f i) f S y b N

def Debit (q : Core Ω f) (e : OrthonormalBasis ι ℝ E) (p : Process A)
    (rate r J L : ℝ) (n b N : ℕ) :=
  ∀ (μ : Measure Y) [IsProbabilityMeasure μ] (S : Y → Motion E)
    (R₀ : Rotor E), (∀ w, dist (S w).2 R₀ ≤ r) →
    ∀ P : Lift E, P.forward q.I → P.forward q.U →
    ∀ y ∈ q.I, ∀ base : Word A n,
    rate*N ≤ Cells.entropy μ univ (record e N S) (blank _) + J +
      L * price p μ (selection e P f S y base b N) b

universe u

theorem debit (q : Core Ω f) (hz : z ∈ q.I)
    (p : Process A) (hp : p.Positive) (e : OrthonormalBasis ι ℝ E)
    (offer : Offers q ι n a) (ha : 0 < a)
    (pe : 0 < η) (ue : η < rank ι) :
    ∃ (r J L : ℝ) (C : ℕ), 0 < r ∧ 0 ≤ L ∧
    ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, C*(N+1) ≤ b →
      ∀ {Y : Type u} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y],
      Debit (Y := Y) q e p ((rank ι:ℝ)-2*η) r J L n b N := by
  obtain ⟨D,slow⟩ := drop q hz
  obtain ⟨s⟩ : Nonempty (Tuning q ι η a D) := prepare _ _ pe ue (by positivity) _
  obtain ⟨h⟩ := focus q ι s.k s.pg
  obtain ⟨B,_,finish⟩ := speed_end q hz s.pb
  let rate := (rank ι:ℝ)-η
  have pr : 0 < rate := sub_pos.mpr ue
  obtain ⟨ε,ep,loss⟩ := Step.allowance D B (div_pos pe pr)
  obtain ⟨κ,hκ,_,tail⟩ := p.tail hp (n+h.o) ep
  let money := Step.reward κ (s.γ/2)
  have pm : 0 < money := Step.reward_pos hκ (half_pos s.pg)
  let M := 2*h.o + s.k
  refine ⟨h.r,units ι+rate*M,fee rate money D (n+h.o),B+(n+h.o),h.pr,?_,?_⟩
  · unfold fee
    positivity
  filter_upwards [eventually_ge_atTop M,eventually_gt_atTop 0] with N big pos
  intro b hb Y _ _ _ μ _ S R₀ near P hI hU y hy base
  have room : B*(N+1)+(n+h.o) ≤ b := by
    rw [add_mul] at hb
    exact le_trans (Nat.add_le_add_left
      (show n+h.o ≤ (n+h.o)*(N+1) by rw [Nat.mul_succ]; omega) _) hb
  let d := N-M
  have many := budget p μ (selection e P f S y base b N) (fun x => chart e R₀ (S x))
    (o := h.o) (d := d) pm pr.le s.pk (by unfold d M; omega) room
    (scale_seen f z) slow s.pb.le (fun w u hu => speed_start f z w s.ub u (h.po.trans hu))
    (fun w u hu => finish w N u hu) tail
    (fun j hj w good u lo hi poor cross => levy q hz hy p hp e μ S offer ha s h R₀ near lo
      (by unfold d M at hi; unfold M at big; omega) P hI hU base (by omega) hκ w good poor
      (slow w) cross)
  have slack := mul_le_mul_of_nonneg_left (loss N pos) pr.le
  rw [←mul_assoc rate (η / rate),mul_div_cancel₀ _ pr.ne'] at slack
  have eq : (d:ℝ)+M = N := by exact_mod_cast Nat.sub_add_cancel big
  have tie : ((rank ι:ℝ)-2*η)*N + η*N = rate*d + rate*M := by
    rw [←mul_add,eq]
    unfold rate
    ring
  linarith only [many,slack,tie,order e μ S R₀ N]

end Pulse

end CutOverlaps.Lorentz
end

/-! Pull the information cost back from the path experiment to the finite fresh word. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology
namespace Pulse
variable {Ω : Set E} {f : A → Lift E} {o x y z : E} {j n m b l : ℕ}
open Motion Phase
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {a δ β : ℝ} {u D : ℕ}
variable [FiniteDimensional ℝ E]
variable {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
variable {γ κ : ℝ} {k N : ℕ}

open GroupGain.Prefix Continuations
variable {η : ℝ}

open Cells Dictionary Dictionary.MetricCode

variable {r J L ρ : ℝ} {p : Process A} {q : Core Ω f} {e : OrthonormalBasis ι ℝ E}

def value (μ : Measure Y) (T : Cells Y) := Cells.entropy μ univ T (blank _)

omit [Finite Y] [MeasurableSingletonClass Y] in
theorem value_map {X : Type*} [MeasurableSpace X] {μ : Measure Y} [IsFiniteMeasure μ]
    {ν : Measure X} {π : Y → X} (h : MeasurePreserving π μ ν) (T : Cells X) :
    value μ (T.read h.measurable) = value ν T := by
  have a := read_entropy h.measurable μ T (blank _)
  rw [h.map_eq] at a
  exact a

omit [LinearOrder ι] [Nonempty A] in
theorem original (p : Process A) (μ : Measure Y) [IsProbabilityMeasure μ]
    (e : OrthonormalBasis ι ℝ E) (F G : Lift E) (f : A → Lift E) (S : Y → Motion E)
    (y : E) (b N : ℕ) :
    invoice p μ (channel e F G f S y b N) 0 =
      value (μ.prod (Angles.marginal p b)) (transmit e F G f S y b N) := by
  have r0 : R A Y 0 = blank _ := by
    apply Cells.ext
    intro z
    rw [blank_at]
    exact eq_univ_of_forall (fun t => show block 0 0 t.2 = block 0 0 z.2 from
      Subsingleton.elim _ _)
  rw [invoice,r0]
  exact value_map (project p μ b) _

def toll (ι : Type*) [Fintype ι] := Natural.fee (Entries ι) (quant ι)

omit [LinearOrder ι] [Nonempty A] in
theorem residual (p : Process A) (μ : Measure Y) [IsProbabilityMeasure μ]
    (e : OrthonormalBasis ι ℝ E) (F G : Lift E) (f : A → Lift E) (S : Y → Motion E)
    (y : E) (b N : ℕ) :
    value μ (record e N S) ≤ invoice p μ (channel e F G f S y b N) b + toll ι := by
  let ν := Angles.marginal p b
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map
    (measurable_block 0 b).aemeasurable
  let P := μ.prod ν
  let O := transmit e F G f S y b N
  let Z := label (Prod.snd : Y × Word A b → Word A b)
  let H := record e N (fun w : Y × Word A b => S w.1)
  have before : Cells.entropy P univ H Z = value μ (record e N S) :=
    GroupGain.given_right μ ν
      (fun z => fun i => digit N 0 (data e (S z.1) i))
      (fun z => fun i => digit N 0 (data e (S z) i)) (fun _ _ _ => Iff.rfl)
  have after : invoice p μ (channel e F G f S y b N) b = Cells.entropy P univ O Z := by
    have h := read_entropy (project p μ b).measurable (μ.prod p.law) O Z
    rw [(project p μ b).map_eq] at h
    exact h
  rw [after,←before]
  refine (comparison P H O Z).trans (add_le_add le_rfl ?_)
  haveI := nonempty_of_isProbabilityMeasure P
  have last : Cells.entropy P univ H (Z.pair O) ≤ P.real univ * toll ι := by
    apply record_price e P MeasurableSet.univ N (quant ι)
    intro x _ y' _ h
    have g := record_close e (show y' ∈ (transmit e F G f S y b N).atPoint x from h.2)
    have same : y'.2 = x.2 := h.1
    unfold applyOffset at g
    rw [same,Motion.right] at g
    rw [quant_eq]
    exact g
  simpa only [probReal_univ,one_mul] using last

end Pulse

end CutOverlaps.Lorentz
end

/-! Disintegration over the labels of one factor. Empty rows appear with coefficient zero. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory
open Cells Dictionary
namespace Pulse
variable {Y X Z : Type*} [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace Z]

theorem value_split (μ : Measure Y) [IsFiniteMeasure μ] (R X : Cells Y) :
    Cells.entropy μ univ X R = ∑ D ∈ R.parts, μ.real D * value (ProbabilityTheory.cond μ D) X := by
  rw [Decision.entropy_base]
  exact Finset.sum_congr rfl (fun _ hd => normalized_entropy μ (R.part_meas hd) X _)

theorem split_prod (μ : Measure Y) [IsFiniteMeasure μ] (ν : Measure X) [IsProbabilityMeasure ν]
    (R : Cells Y) (T : Cells (Y × X)) :
    Cells.entropy (μ.prod ν) univ T (R.read measurable_fst) =
      ∑ D ∈ R.parts, μ.real D * value ((ProbabilityTheory.cond μ D).prod ν) T := by
  letI : Nonempty X := nonempty_of_isProbabilityMeasure ν
  let x := Classical.arbitrary X
  let sh := fun D : Set Y => D ×ˢ (univ : Set X)
  have es (z : Y × X) : (R.read measurable_fst).atPoint z = sh (R.atPoint z.1) := by
    ext w
    exact ⟨fun h => ⟨h,mem_univ _⟩,fun h => h.1⟩
  have rows : (R.read (measurable_fst (β := X))).parts = R.parts.image sh := by
    ext D
    constructor
    · intro h
      obtain ⟨z,rfl⟩ := (R.read measurable_fst).represented h
      exact Finset.mem_image.mpr ⟨_,R.finite.mem_toFinset.mpr (mem_range_self z.1),(es z).symm⟩
    · intro h
      obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨y,rfl⟩ := R.represented hu
      exact (R.read measurable_fst).finite.mem_toFinset.mpr ⟨(y,x),es _⟩
  have inj : Function.Injective sh := by
    intro D D' h
    ext y
    have hh := Set.ext_iff.mp h (y,x)
    simpa [sh] using hh
  rw [value_split,rows,Finset.sum_image inj.injOn]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [show sh D = D ×ˢ (univ : Set X) by rfl,measureReal_prod_prod,probReal_univ,mul_one]
  rw [ProbabilityTheory.cond,ProbabilityTheory.cond,Measure.prod_prod,
    measure_univ,mul_one,Measure.prod_smul_left,Measure.restrict_prod_eq_prod_univ]

end Pulse

end CutOverlaps.Lorentz
end

/-! Averaging an affine bound over the positive rows of a finite probability vector. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory
open Cells Dictionary
namespace Pulse
variable {Y X Z : Type*} [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace Z]

theorem affinity {X Y : Type*} [Fintype Y] (D : Finset X) (w x : X → ℝ) (y : X → Y → ℝ)
    (h : ∑ i ∈ D, w i = 1) (pos : ∀ i, 0 ≤ w i) (z J L t : ℝ)
    (row : ∀ i ∈ D, w i ≠ 0 → z ≤ x i + J + L * ∑ j, (y i j - x i + t)) :
    z ≤ (∑ i ∈ D, w i * x i) + J +
      L * ∑ j, ((∑ i ∈ D, w i * y i j) - (∑ i ∈ D, w i * x i) + t) := by
  have low (i : X) (hi : i ∈ D) :
      w i * z ≤ w i * x i + w i * J + L * ∑ j, (w i*y i j - w i*x i + w i*t) := by
    by_cases he : w i = 0
    · simp [he]
    have m := mul_le_mul_of_nonneg_left (row i hi he) (pos i)
    rw [mul_add,mul_add,mul_left_comm (w i) L _,Finset.mul_sum] at m
    simpa only [mul_add,mul_sub] using m
  have r := Finset.sum_le_sum low
  rw [←Finset.sum_mul,h,one_mul,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ←Finset.sum_mul,h,one_mul,←Finset.mul_sum,Finset.sum_comm] at r
  simpa only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,h,one_mul] using r

end Pulse

end CutOverlaps.Lorentz
end

/-! Apply the derivative debit on a conditional law, with no full-support hypothesis on the finite noise. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology
namespace Pulse
variable {Ω : Set E} {f : A → Lift E} {o x y z : E} {j n m b l : ℕ}
open Motion Phase
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {a δ β : ℝ} {u D : ℕ}
variable [FiniteDimensional ℝ E]
variable {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
variable {γ κ : ℝ} {k N : ℕ}

open GroupGain.Prefix Continuations
variable {η : ℝ}

open Cells Dictionary Dictionary.MetricCode

variable {r J L ρ : ℝ} {p : Process A} {q : Core Ω f} {e : OrthonormalBasis ι ℝ E}

open scoped GroupGain

def reception (e : OrthonormalBasis ι ℝ E) (P : Lift E) (f : A → Lift E)
    (S : Y → Motion E) (y : E) (base : Word A n) (b N : ℕ) (i : Word A n) :=
  transmit e (P * word f base) (P * word f i) f S y b N

omit [Nonempty A] [LinearOrder ι] in
theorem Debit.isolate (d : Debit (Y := Y) q e p ρ r J L n b N) (pl : 0 ≤ L)
    (μ : Measure Y) [IsProbabilityMeasure μ] (S : Y → Motion E)
    (R₀ : Rotor E) (near : ∀ᵐ w ∂μ, dist (S w).2 R₀ ≤ r)
    (P : Lift E) (hI : P.forward q.I) (hU : P.forward q.U) (hy : y ∈ q.I)
    (base : Word A n) :
    ρ*N ≤ value μ (record e N S) + J + L *
      ∑ i, (value (μ.prod (Angles.marginal p b)) (reception e P f S y base b N i) -
        value μ (record e N S) + toll ι) := by
  obtain ⟨z,hz⟩ := near.exists
  let π := fun w => if dist (S w).2 R₀ ≤ r then w else z
  have same : ∀ᵐ w ∂μ, π w = id w := near.mono fun _ h => if_pos h
  have mp : MeasurePreserving π μ μ := ⟨measurable_of_finite _, (Measure.map_congr same).trans
    Measure.map_id⟩
  have rg : ∀ w, dist (S (π w)).2 R₀ ≤ r := by
    intro w
    unfold π
    split
    · assumption
    exact hz
  have e₀ : value μ (record e N (S ∘ π)) = value μ (record e N S) :=
    value_map mp (record e N S)
  have e₁ (i : Word A n) :
      value (μ.prod (Angles.marginal p b)) (reception e P f (S ∘ π) y base b N i) =
      value (μ.prod (Angles.marginal p b)) (reception e P f S y base b N i) :=
    value_map (mp.prod (MeasurePreserving.id _)) (reception e P f S y base b N i)
  rw [←e₀]
  refine (d μ (S ∘ π) R₀ rg P hI hU y hy base).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) pl))
  rw [←e₁ i]
  unfold selection reception
  rw [original]
  linarith only [residual p μ e (P * word f base) (P * word f i) f (S ∘ π) y b N]

end Pulse

end CutOverlaps.Lorentz
end

/-! The channel bound averaged over arbitrary visible data, provided that the visible angle specifies one fixed coarse chart. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology
namespace Pulse
variable {Ω : Set E} {f : A → Lift E} {o x y z : E} {j n m b l : ℕ}
open Motion Phase
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {a δ β : ℝ} {u D : ℕ}
variable [FiniteDimensional ℝ E]
variable {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
variable {γ κ : ℝ} {k N : ℕ}

open GroupGain.Prefix Continuations
variable {η : ℝ}

open Cells Dictionary Dictionary.MetricCode

variable {r J L ρ : ℝ} {p : Process A} {q : Core Ω f} {e : OrthonormalBasis ι ℝ E}

open scoped GroupGain

abbrev cost {X : Type*} [MeasurableSpace X] (μ : Measure X) (T R : Cells X) :=
  Cells.entropy μ univ T R

def Cluster (S : Y → Motion E) (r : ℝ) (R : Cells Y) :=
  ∀ x, ∃ R₀ : Rotor E, ∀ y ∈ R.atPoint x, dist (S y).2 R₀ ≤ r

omit [Nonempty A] [LinearOrder ι] in
theorem Debit.conditional (d : Debit (Y := Y) q e p ρ r J L n b N) (pl : 0 ≤ L)
    (μ : Measure Y) [IsProbabilityMeasure μ] (S : Y → Motion E) (R : Cells Y)
    (near : Cluster S r R)
    (P : Lift E) (hI : P.forward q.I) (hU : P.forward q.U) (hy : y ∈ q.I)
    (base : Word A n) :
    ρ*N ≤ cost μ (record e N S) R + J + L *
      ∑ i, (cost (μ.prod (Angles.marginal p b)) (reception e P f S y base b N i)
        (R.read measurable_fst) - cost μ (record e N S) R + toll ι) := by
  have one : ∑ D ∈ R.parts, μ.real D = 1 := by
    simpa only [univ_inter,probReal_univ] using R.mass_sum μ MeasurableSet.univ
  let X (D : Set Y) := value (ProbabilityTheory.cond μ D) (record e N S)
  let T (D : Set Y) (i : Word A n) := value
    ((ProbabilityTheory.cond μ D).prod (Angles.marginal p b)) (reception e P f S y base b N i)
  simp only [cost,split_prod μ (Angles.marginal p b),value_split μ]
  apply affinity R.parts μ.real X T one (fun _ => measureReal_nonneg)
  intro D hd h
  obtain ⟨w,rfl⟩ := R.represented hd
  obtain ⟨R₀,cl⟩ := near w
  haveI := ProbabilityTheory.cond_isProbabilityMeasure
    ((measureReal_eq_zero_iff (measure_ne_top _ _)).not.mp h)
  exact d.isolate pl _ S R₀ (ProbabilityTheory.ae_cond_of_forall_mem (R.meas w) cl)
    P hI hU hy base

end Pulse

end CutOverlaps.Lorentz
end

/-! Independent factors retain their conditional entropies when both visible labels are disclosed. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory
open Cells Dictionary
namespace Pulse
variable {Y X Z : Type*} [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace Z]

variable (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]

def both (G : Cells X) (R : Cells Y) : Cells (X × Y) :=
  (G.read measurable_fst).pair (R.read measurable_snd)

theorem both_at (G : Cells X) (R : Cells Y) (t : X × Y) :
    (both G R).atPoint t = G.atPoint t.1 ×ˢ R.atPoint t.2 := rfl

theorem only_first (G : Cells X) :
    value (μ.prod ν) (G.read measurable_fst) = value μ G :=
  value_map (show MeasurePreserving Prod.fst (μ.prod ν) μ from
    ⟨measurable_fst,Measure.fst_prod⟩) G

theorem only_last (R : Cells Y) :
    value (μ.prod ν) (R.read measurable_snd) = value ν R :=
  value_map (show MeasurePreserving Prod.snd (μ.prod ν) ν from
    ⟨measurable_snd,Measure.snd_prod⟩) R

theorem value_both (G : Cells X) (R : Cells Y) :
    value (μ.prod ν) (both G R) = value μ G + value ν R := by
  have sep : Separate (μ.prod ν) (R.read measurable_snd) (G.read measurable_fst) := by
    intro z
    have a : (G.read measurable_fst).atPoint z = G.atPoint z.1 ×ˢ (univ : Set Y) := by
      ext t
      exact ⟨fun h => ⟨h,mem_univ _⟩,fun h => h.1⟩
    have b : (R.read measurable_snd).atPoint z = (univ : Set X) ×ˢ R.atPoint z.2 := by
      ext t
      exact ⟨fun h => ⟨mem_univ _,h⟩,fun h => h.2⟩
    have ab : (G.atPoint z.1 ×ˢ (univ : Set Y)) ∩ ((univ : Set X) ×ˢ R.atPoint z.2) =
        G.atPoint z.1 ×ˢ R.atPoint z.2 := by ext; simp
    rw [a,b,ab,measureReal_prod_prod,measureReal_prod_prod,measureReal_prod_prod,
      probReal_univ,probReal_univ,mul_one,one_mul]
  have h := sep.zero
  rw [cmi,pair_unit,sub_eq_zero] at h
  rw [←only_first μ ν G,←only_last μ ν R]
  unfold value both
  rw [Shared.chain,pair_unit,h]

theorem equation (μ : Measure X) [IsProbabilityMeasure μ] (T R : Cells X) :
    cost μ T R = value μ (R.pair T) - value μ R := by
  unfold cost value
  rw [Shared.chain,pair_unit,add_sub_cancel_left]

theorem cost_first (T G : Cells X) (R : Cells Y) :
    cost (μ.prod ν) (T.read measurable_fst) (both G R) = cost μ T G := by
  have combine : (both G R).pair (T.read measurable_fst) = both (G.pair T) R :=
    regroup _ _ _
  rw [equation,equation μ,combine,value_both,value_both]
  ring

theorem cost_last (T R : Cells Y) (G : Cells X) :
    cost (μ.prod ν) (T.read measurable_snd) (both G R) = cost ν T R := by
  have combine : (both G R).pair (T.read measurable_snd) = both G (R.pair T) :=
    Cells.pair_assoc _ _ _
  rw [equation,equation ν,combine,value_both,value_both]
  ring

end Pulse

end CutOverlaps.Lorentz
end

/-! Remove the auxiliary finite net from the visible labels. Its entropy is paid only as an additive constant. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology
namespace Pulse
variable {Ω : Set E} {f : A → Lift E} {o x y z : E} {j n m b l : ℕ}
open Motion Phase
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {a δ β : ℝ} {u D : ℕ}
variable [FiniteDimensional ℝ E]
variable {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
variable {γ κ : ℝ} {k N : ℕ}

open GroupGain.Prefix Continuations
variable {η : ℝ}

open Cells Dictionary Dictionary.MetricCode

variable {r J L ρ : ℝ} {p : Process A} {q : Core Ω f} {e : OrthonormalBasis ι ℝ E}

open scoped GroupGain

def Excess (q : Core Ω f) (e : OrthonormalBasis ι ℝ E) (p : Process A)
    (ρ J L U : ℝ) (n b N : ℕ) :=
  ∀ (μ : Measure Y) [IsProbabilityMeasure μ] (S : Y → Motion E) (R : Cells Y)
    (P : Lift E), P.forward q.I → P.forward q.U →
    ∀ y ∈ q.I, ∀ base : Word A n,
    ρ*N ≤ cost μ (record e N S) R + J + L *
      ∑ i, (cost (μ.prod (Angles.marginal p b)) (reception e P f S y base b N i)
        (R.read measurable_fst) - cost μ (record e N S) R + U)

universe u

theorem reveal (pr : 0 < r) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ U : ℝ, ∀ {Y : Type u} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y],
      ∀ (μ : Measure Y) [IsProbabilityMeasure μ] (S : Y → Motion E) (R : Cells Y),
    ∃ T : Cells Y, Cluster S r (R.pair T) ∧ cost μ T R ≤ U := by
  obtain ⟨t,cover⟩ := net E pr
  obtain ⟨w,hw,_⟩ := cover 1
  choose c hc cl using cover
  refine ⟨bits (1/(t.card:ℝ)),?_⟩
  intro Y _ _ _ μ _ S R
  let T := label (fun x => c (S x).2)
  refine ⟨T,?_,?_⟩
  · intro x
    refine ⟨c (S x).2,?_⟩
    intro y h
    rw [←show c (S y).2 = c (S x).2 from h.2]
    exact cl _
  have l : Lists T R t.card := by
    intro x
    refine ⟨t.image (fun a => {y | c (S y).2 = a}),Finset.card_image_le,?_⟩
    intro y _
    exact Finset.mem_image.mpr ⟨_,hc (S y).2,rfl⟩
  simpa only [probReal_univ,one_mul] using l.price μ
    (Finset.card_pos.mpr ⟨w,hw⟩) MeasurableSet.univ

omit [Nonempty A] [LinearOrder ι] in
theorem Debit.undo {U : ℝ} (d : Debit (Y := Y) q e p ρ r J L n b N) (pl : 0 ≤ L)
    (cover : ∀ (μ : Measure Y) [IsProbabilityMeasure μ] (S : Y → Motion E) (R : Cells Y),
    ∃ T : Cells Y, Cluster S r (R.pair T) ∧ cost μ T R ≤ U) :
    Excess (Y := Y) q e p ρ J L (U+toll ι) n b N := by
  intro μ _ S R P hI hU y hy base
  obtain ⟨T,near,bound⟩ := cover μ S R
  refine (d.conditional pl μ S _ near P hI hU hy base).trans
    (add_le_add (add_le_add (entropy_mono μ MeasurableSet.univ _ (R.fst T)) le_rfl)
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) pl))
  have first := entropy_mono (μ.prod (Angles.marginal p b)) MeasurableSet.univ
    (reception e P f S y base b N i) (read_refines measurable_fst (R.fst T))
  have second := comparison μ (record e N S) T R
  unfold cost at *
  linarith only [first,second,bound]

end Pulse

end CutOverlaps.Lorentz
end
