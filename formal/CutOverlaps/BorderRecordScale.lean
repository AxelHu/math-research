import CutOverlaps.JunctionChain
import CutOverlaps.JunctionLocalization
import CutOverlaps.JunctionMoments
import CutOverlaps.JunctionPosterior
import CutOverlaps.JunctionSpelling
import CutOverlaps.LineBernoulli

/-! Public interface for the record process. The past density is specified on the actual product of half-line spaces, with one simultaneous version for all future rows. All block entropies here use natural logarithms. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

abbrev Code (N : ℕ) := Fin (2*(N+3))
abbrev Letter (N : ℕ) (R : Type u) := Code N × R

def legal (quiet : R) (P : Finset (Code N)) (a : Letter N R) := a.1 ∈ P → a.2 = quiet

structure Settings (N J : ℕ) (ε τ χ : ℝ) (Ω : ℝ → ℝ) : Prop where
  epos : 0 < ε
  tpos : 0 < τ
  jpos : 1 ≤ J
  large : 5 ≤ N
  close : (N:ℝ)/(N-1) < 1+ε
  few : (J:ℝ)/N < min τ 1
  low : Real.log N < χ
  high : χ < Real.log (2*N)
  mono : MonotoneOn Ω (Ici 1)
  growth : ∀ t ≥ 1, Real.exp t ≤ Ω t

structure Factor {A : Type u} [MeasurableSpace A] (p : Junction.Law A) where
  Seed : Type u
  [meas : MeasurableSpace Seed]
  draw : Measure Seed
  [prob : IsProbabilityMeasure draw]
  showPath : Path Seed → Path A
  realization : MeasurePreserving showPath (Line.independent draw) p.μ
  shift_eq : Function.Semiconj showPath (shift 1) (shift 1)

attribute [instance] Factor.meas Factor.prob

abbrev Pair (N : ℕ) (R : Type u) := Stream (Letter N R) × Stream (Letter N R)

variable [MeasurableSpace R]

def row (p : Junction.Law (Letter N R)) (g : Pair N R → ℝ)
    (y : Stream (Letter N R)) : Measure (Stream (Letter N R)) :=
  p.pair.fst.withDensity (fun x => ENNReal.ofReal (g (x,y)))

structure Rows (p : Junction.Law (Letter N R)) (g : Pair N R → ℝ)
    (J : ℕ) (ε τ : ℝ) (Ω : ℝ → ℝ) : Prop where
  measurable : Measurable g
  nonnegative : ∀ z, 0 ≤ g z
  density : p.pair = (p.pair.fst.prod p.pair.snd).withDensity
    (fun z => ENNReal.ofReal (g z))
  probability : ∀ y, IsProbabilityMeasure (row p g y)
  small : ∀ y, (∫⁻ x in {x | 1+ε < g (x,y)}, ENNReal.ofReal (Ω (g (x,y))) ∂row p g y)
    ≤ ENNReal.ofReal τ
  common : ∀ F : Finset (Stream (Letter N R)), ∃ m : Measure (Stream (Letter N R)),
    (∀ y ∈ F, m ≤ row p g y) ∧ m univ ≤ 1 ∧ 0 < m univ ∧
      (F.card ≤ J → 1-τ < m.real univ)

variable [Fintype R] [MeasurableSingletonClass R]

def digits (N : ℕ) (R : Type u) [MeasurableSpace R] [MeasurableSingletonClass R] [Fintype R]
    (n : ℕ) : Report (Path (Letter N R)) (Word (Code N) n) :=
  (Scheme.raw (Letter N R) n).post (fun w i => (w i).1)

def cost (p : Junction.Law (Letter N R)) (n : ℕ) :=
  Report.H p.μ (digits N R n) * Real.log 2

def whole (p : Junction.Law (Letter N R)) (n : ℕ) :=
  Report.H p.μ (Scheme.raw (Letter N R) n) * Real.log 2

structure Output (quiet : R) (N J : ℕ) (ε τ χ : ℝ) (Ω : ℝ → ℝ) where
  P : Finset (Code N)
  two : P.card = 2
  p : Junction.Law (Letter N R)
  iid : Factor p
  allowed : ∀ᵐ x ∂p.μ, ∀ k, legal quiet P (x k)
  full : ∀ n (w : Word (Letter N R) n), (∀ i, legal quiet P (w i)) →
    0 < p.μ {x | block 0 n x = w}
  gate : p.μ.real {x | (x 0).1 ∈ P} ≤ 1 / (N:ℝ) + τ
  rare : p.μ.real {x | (x 0).2 ≠ quiet} < τ
  rate : Tendsto (fun n : ℕ => cost p n / n) atTop (𝓝 χ)
  joint_rate : Tendsto (fun n : ℕ => whole p n / n) atTop (𝓝 χ)
  read : Stream (Code N) → R
  known : Measurable read
  decode : ∀ᵐ x ∂p.μ, ∀ k : ℤ, (x k).2 = read (fun i => (x (k+i)).1)
  g : Pair N R → ℝ
  rows : Rows p g J ε τ Ω

end Record

end CutOverlaps.History.Tail
end

/-! Unary writing reaches every finite reading list. A writing digit or a switch each costs one of the three exceptional positions, without a separate code for a list terminator. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

abbrev Raw (N : ℕ) := Fin 3 ⊕ Fin N

instance : MeasurableSingletonClass (Raw N) where
  measurableSet_singleton a :=
    ⟨(Set.to_countable ((Sum.inl : Fin 3 → Raw N) ⁻¹' {a})).measurableSet,
      (Set.to_countable ((Sum.inr : Fin N → Raw N) ⁻¹' {a})).measurableSet⟩

def star [NeZero N] : Raw N := .inr 0
abbrev Request (N : ℕ) [NeZero N] (quiet : R) :=
  {z : Raw N × R // z.1 = star → z.2 = quiet}

inductive Node (N : ℕ) [NeZero N] (quiet : R)
  | write (i : ℕ)
  | read (w : List (Request N quiet))

variable [NeZero N] {quiet : R}

instance : MeasurableSpace (Node N quiet) := ⊤
instance : MeasurableSingletonClass (Node N quiet) := ⟨fun _ => trivial⟩

def home : Node N quiet := .write 0

def denied : Node N quiet → Raw N
  | .read (t :: _) => t.1.1
  | _ => .inl 2

def say : Node N quiet → Raw N → R
  | .read (t :: _), a => if t.1.1 = a then t.1.2 else quiet
  | _, _ => quiet

theorem say_star (s : Node N quiet) : say s star = quiet := by
  cases s with
  | write => rfl
  | read w =>
    cases w with
    | nil => rfl
    | cons t =>
      simp only [say]
      exact ite_eq_right_iff.mpr t.2

def depth : Node N quiet → ℕ
  | .read w => w.length
  | _ => 0

variable [Fintype R]

instance : Countable (Node N quiet) := by
  let f : Node N quiet → ℕ ⊕ List (Request N quiet)
    | .write i => .inl i
    | .read w => .inr w
  exact Function.Injective.countable (f := f) (by
    rintro (_ | _) (_ | _) h <;> simp_all [f])

def number : List (Request N quiet) → ℕ :=
  (Countable.exists_injective_nat _).choose

def book : ℕ → List (Request N quiet) := Function.invFun number

theorem load_list (w : List (Request N quiet)) : book (number w) = w :=
  Function.leftInverse_invFun (Countable.exists_injective_nat _).choose_spec w

def step : Node N quiet → Raw N → Node N quiet
  | .write i, .inl j =>
    if j = 0 then .write (i+1) else if j = 1 then .read (book i) else home
  | .read (t :: w), a => if t.1.1 = a then .read w else home
  | _, _ => home

theorem tick (i : ℕ) : step (.write i : Node N quiet) (.inl 0) = .write (i+1) := rfl
theorem switch (i : ℕ) : step (.write i : Node N quiet) (.inl 1) = .read (book i) := rfl

theorem step_star (s : Node N quiet) :
    step s star = home ∨ depth (step s star) < depth s := by
  cases s with
  | write i => exact .inl rfl
  | read w =>
    cases w with
    | nil => exact .inl rfl
    | cons t w =>
      simp only [step]
      split
      · exact .inr (Nat.lt_succ_self w.length)
      exact .inl rfl

end Record

end CutOverlaps.History.Tail
end

/-! Removing one fixed countable boundary variable from a finite-alphabet block report has zero entropy cost per digit. No finite-entropy condition on that variable is used. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

variable [Countable S]

theorem tight (μ : Measure X) [IsProbabilityMeasure μ] (Y : Report X S) :
    Tendsto (fun T : Finset S => μ.real (Y.outside T)) atTop (𝓝 0) := by
  have e (T : Finset S) : μ.real (Y.outside T) = 1-∑ s ∈ T, Report.mass μ Y s := by
    have m : MeasurableSet (Y.read ⁻¹' (T : Set S)) := Y.observe (fun s => s ∈ T)
    change μ.real ((Y.read ⁻¹' (T : Set S))ᶜ) = _
    rw [measureReal_compl m,probReal_univ,←sum_measureReal_preimage_singleton T
      (f := Y.read) (fun s _ => Y.row s)]
    rfl
  simp only [e]
  simpa only [sub_self] using
    (tendsto_const_nhds (x := (1:ℝ))).sub (Report.total μ Y)

variable {I : Type*} [Fintype I] [Nonempty I]

theorem erase_state (μ : Measure X) [IsProbabilityMeasure μ] (Y : Report X S)
    (B : ∀ n, Report X (Word I n)) {h : ℝ}
    (e : ∀ n, Report.given μ (B n) Y = n * h) :
    Tendsto (fun n : ℕ => Report.H μ (B n) / n) atTop (𝓝 h) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have k := (Report.conditional_cost Y (Report.uniform μ (B n)).1).2
    rw [e] at k
    exact ha.trans_le ((le_div_iff₀' (by positivity)).mpr k)
  intro a ha
  let L := Real.log (Fintype.card I) / Real.log 2
  have r := ((tight μ Y).mul_const L).const_add h
  rw [zero_mul,add_zero] at r
  obtain ⟨T,hT⟩ := (r.eventually (gt_mem_nhds ha)).exists
  let c := (T.card + 1:ℝ)/Real.log 2
  let q := μ.real (Y.outside T)
  have hi : h + q*L + 0 < a := by rwa [add_zero]
  have small := ((tendsto_const_nhds (x := c)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_add (h+q*L)
  filter_upwards [small.eventually (gt_mem_nhds hi),eventually_gt_atTop (0:ℕ)] with n v hn
  have k := Report.endpoint_price μ (B n) Y T
  simp only [e,Word,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow,
    mul_div_assoc] at k
  have upper : Report.H μ (B n) ≤ n*h + c + q * (n*L) := k
  apply lt_of_le_of_lt _ v
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)),add_mul,
    div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  linarith only [upper]

end Record

end CutOverlaps.History.Tail
end

/-! A restricted likelihood estimate and a product density from a simultaneous family of row densities. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

theorem bound_on {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ac : μ ≪ ν) {E : Set X} (hE : MeasurableSet E) {c : ℝ} (hc : 0 ≤ c)
    (dom : ∀ U : Set X, MeasurableSet U → U ⊆ E → μ U ≤ ENNReal.ofReal c * ν U) :
    ∀ᵐ x ∂μ, x ∈ E → (μ.rnDeriv ν x).toReal ≤ c := by
  apply ac.ae_le
  change ∀ᵐ x ∂ν, x ∈ E → (μ.rnDeriv ν x).toReal ≤ c
  rw [←ae_restrict_iff' hE]
  apply ae_le_of_forall_setIntegral_le Measure.integrable_toReal_rnDeriv.restrict
    (integrable_const c)
  intro U hU _
  rw [Measure.restrict_restrict hU,Measure.setIntegral_toReal_rnDeriv ac,
    setIntegral_const,smul_eq_mul,mul_comm]
  have f : ENNReal.ofReal c * ν (U ∩ E) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν _)
  simpa only [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc] using
    ENNReal.toReal_mono f (dom (U ∩ E) (hU.inter hE) inter_subset_right)

theorem density_from_rows [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Measure Y) [IsProbabilityMeasure κ]
    (u : S × Y → X) (mu : Measurable u) (g : X × Y → ℝ≥0∞) (mg : Measurable g)
    (rows : ∀ y, ν.map (fun a => u (a,y)) = μ.withDensity (fun x => g (x,y))) :
    (ν.prod κ).map (fun z => (u z,z.2)) = (μ.prod κ).withDensity g := by
  ext E hE
  rw [Measure.map_apply (mu.prodMk measurable_snd) hE,
    Measure.prod_apply_symm ((mu.prodMk measurable_snd) hE),
    withDensity_apply g hE,←lintegral_indicator hE,
    lintegral_prod_symm _ (mg.indicator hE).aemeasurable]
  refine lintegral_congr fun y => ?_
  have m : Measurable (fun a => u (a,y)) := mu.comp measurable_prodMk_right
  have k : MeasurableSet ((fun x => (x,y)) ⁻¹' E) := measurable_prodMk_right hE
  change ν ((fun a => u (a,y)) ⁻¹' ((fun x => (x,y)) ⁻¹' E)) = _
  rw [←Measure.map_apply m k,rows,withDensity_apply _ k,←lintegral_indicator k]
  exact lintegral_congr (fun x => by
    simp only [Set.indicator,mem_preimage])

end Record

end CutOverlaps.History.Tail
end

/-! Splitting an iid path produces two independent iid tapes in the generating and observing directions. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

open CommonStates.Process

variable (ν : Measure X) [IsProbabilityMeasure ν]

theorem restrict_line {f : ℕ → ℤ} (hf : Function.Injective f) :
    (Line.independent ν).map (fun x i => x (f i)) = Tape.law ν := by
  refine Measure.eq_infinitePi (fun _ => ν) ?_
  intro s t ht
  let g := Function.invFun f
  have gf : Function.LeftInverse g f := Function.leftInverse_invFun hf
  have e : (fun (x : Path X) i => x (f i)) ⁻¹' (s : Set ℕ).pi t =
      (s.image f : Set ℤ).pi (fun j => t (g j)) := by
    ext x
    constructor
    · intro h j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      change x (f i) ∈ t (g (f i))
      rw [gf i]
      exact h i hi
    intro h i hi
    have m := h (f i) (Finset.mem_image_of_mem f hi)
    change x (f i) ∈ t (g (f i)) at m
    rw [gf i] at m
    exact m
  have m : Measurable (fun (x : Path X) i => x (f i)) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply (f i))
  rw [Measure.map_apply m
    (MeasurableSet.pi s.countable_toSet (fun i _ => ht i)),e,
    Line.independent,Measure.infinitePi_pi _ (fun j _ => ht (g j)),
    Finset.prod_image hf.injOn]
  exact Finset.prod_congr rfl (fun i _ => by simp only [gf i])

theorem independent_past : (Line.independent ν).map past = Tape.law ν :=
  restrict_line ν (f := fun i => -(i:ℤ)-1) (fun _ _ h => by dsimp only at h; omega)

theorem independent_future : (Line.independent ν).map Junction.future = Tape.law ν := by
  have eq : Junction.future (A := X) = (fun x i => x (i : ℤ)) :=
    funext (fun x => funext (fun i => future_at x i))
  rw [eq]
  exact restrict_line ν (f := fun i => (i:ℤ)) (fun _ _ h => by dsimp only at h; omega)

theorem independent_cut :
    (Line.independent ν).map (cut 0) = (Tape.law ν).prod (Tape.law ν) := by
  conv_lhs => rw [←Line.independent_splice ν 0,joint,
    Measure.map_map (m_cut _) (measurable_splice _)]
  have e : cut 0 ∘ (splice (A := X) 0) = Prod.map past Junction.future := by
    funext z
    change cut 0 (splice 0 (z.1,z.2)) = _
    rw [←sew_of,cut_sew]
    rfl
  rw [e,←Measure.map_prod_map _ _ past_m future_m,independent_past,independent_future]

end Record

end CutOverlaps.History.Tail
end

/-! Counting the reset symbols shared by a finite family of states. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

variable [NeZero N] {quiet : R}

theorem raw_card (N : ℕ) : Fintype.card (Raw N) = N+3 := by
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Nat.add_comm]

def normal (N : ℕ) : Finset (Raw N) := Finset.univ.image Sum.inr

theorem normal_card (N : ℕ) : (normal N).card = N := by
  rw [normal,Finset.card_image_of_injective _ Sum.inr_injective,
    Finset.card_univ,Fintype.card_fin]

omit [NeZero N] in
theorem normal_mem {a : Raw N} : a ∈ normal N ↔ ∃ z, a = .inr z := by
  simp [normal,eq_comm]

theorem special (i : Fin 3) : Sum.inl i ∉ normal N := by
  simp [normal]

def safe (s : Node N quiet) : Finset (Raw N) := (normal N).erase (denied s)

theorem safe_home (i : ℕ) : safe (.write i : Node N quiet) = normal N :=
  Finset.erase_eq_of_notMem (special 2)

theorem safe_lo (s : Node N quiet) : N-1 ≤ (safe s).card := by
  by_cases h : denied s ∈ normal N
  · rw [safe,Finset.card_erase_of_mem h,normal_card]
  rw [safe,Finset.erase_eq_of_notMem h,normal_card]
  omega

theorem safe_hi (s : Node N quiet) : (safe s).card ≤ N :=
  Finset.card_erase_le.trans_eq (normal_card _)

def jointSafe (F : Finset (Node N quiet)) := normal N \ F.image denied

theorem joint_lo (F : Finset (Node N quiet)) : N-F.card ≤ (jointSafe F).card := by
  apply le_trans _ (Finset.le_card_sdiff _ _)
  rw [normal_card]
  exact Nat.sub_le_sub_left Finset.card_image_le _

theorem joint_sub {F : Finset (Node N quiet)} {s} (h : s ∈ F) :
    jointSafe F ⊆ safe s := by
  intro a ha
  obtain ⟨m,n⟩ := Finset.mem_sdiff.mp ha
  exact Finset.mem_erase.mpr ⟨fun e => n (e.symm ▸ Finset.mem_image_of_mem denied h),m⟩

theorem double_safe (s t : Node N quiet) (h : 3 ≤ N) :
    ∃ a, a ∈ safe s ∧ a ∈ safe t := by
  have c : ({s,t} : Finset (Node N quiet)).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans_eq (by simp)
  obtain ⟨a,m⟩ := Finset.card_pos.mp ((show 0 < N-({s,t} : Finset (Node N quiet)).card by
    omega).trans_le (joint_lo _))
  exact ⟨a,joint_sub (by simp) m,joint_sub (by simp) m⟩

variable [Fintype R]

theorem reset {s : Node N quiet} {a} (h : a ∈ safe s) :
    say s a = quiet ∧ step s a = home := by
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp h
  obtain ⟨z,rfl⟩ := normal_mem.mp mem
  cases s with
  | write => exact ⟨rfl,rfl⟩
  | read w =>
    cases w with
    | nil => exact ⟨rfl,rfl⟩
    | cons t w =>
      change Sum.inr z ≠ t.1.1 at ne
      simp [say,step,ne.symm]

end Record

end CutOverlaps.History.Tail
end

/-! Eventually constant countable-valued sequences have a measurable limiting value, with an arbitrary specified default when stabilization fails. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

def settle (a : S) (y : ℕ → S) :=
  if h : ∃ b, ∀ᶠ n in atTop, y n = b then h.choose else a

theorem settle_eq (a : S) {y : ℕ → S} {b : S} (hb : ∀ᶠ n in atTop, y n = b) :
    settle a y = b := by
  have h : ∃ b, ∀ᶠ n in atTop, y n = b := ⟨b,hb⟩
  obtain ⟨n,hn,hn'⟩ := (h.choose_spec.and hb).exists
  rw [settle,dif_pos h]
  exact hn.symm.trans hn'

theorem settle_m [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] (a : S) {y : ℕ → X → S} (hy : ∀ n, Measurable (y n)) :
    Measurable (fun x => settle a (fun n => y n x)) := by
  let E := fun b => {x | ∀ᶠ n in atTop, y n x = b}
  have m : ∀ b, MeasurableSet (E b) := by
    intro b
    have eq : E b = ⋃ k : ℕ, ⋂ n : ℕ, ⋂ (_ : k ≤ n), y n ⁻¹' {b} := by
      ext x
      simp [E,eventually_atTop]
    rw [eq]
    exact MeasurableSet.iUnion (fun k => MeasurableSet.iInter (fun n =>
      MeasurableSet.iInter (fun _ => hy n (measurableSet_singleton b))))
  apply measurable_to_countable'
  intro b
  have e : (fun x => settle a (fun n => y n x)) ⁻¹' {b} =
      E b ∪ ((⋃ t, E t)ᶜ ∩ {x : X | a = b}) := by
    ext x
    change settle a (fun n => y n x) = b ↔ _
    by_cases h : ∃ t, x ∈ E t
    · obtain ⟨t,ht⟩ := h
      rw [settle_eq a (show ∀ᶠ n in atTop, y n x = t from ht)]
      constructor
      · rintro rfl; exact .inl ht
      rintro (hb | ⟨ne,_⟩)
      · obtain ⟨i,h₁,h₂⟩ := (Filter.Eventually.and ht hb).exists
        exact h₁.symm.trans h₂
      exact (ne (Set.mem_iUnion.mpr ⟨t,ht⟩)).elim
    rw [settle,dif_neg (show ¬∃ t, ∀ᶠ n in atTop, y n x = t from h)]
    simp only [mem_union,mem_inter_iff,mem_compl_iff,mem_iUnion,mem_setOf_eq]
    exact ⟨fun eq => .inr ⟨h,eq⟩,fun h' =>
      h'.elim (fun hb => (h ⟨b,hb⟩).elim) And.right⟩
  rw [e]
  exact (m b).union ((MeasurableSet.iUnion m).compl.inter
    (measurableSet_eq_fun measurable_const measurable_const))

theorem stabilize {y : ℕ → S} (h : ∀ᶠ n in atTop, y n = y (n+1)) (a : S) :
    ∀ᶠ n in atTop, y n = settle a y := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  have stop : ∀ᶠ n in atTop, y n = y k := by
    refine eventually_atTop.mpr ⟨k,?_⟩
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ i hi ih => exact (hk i hi).symm.trans ih
  rw [settle_eq a stop]
  exact stop

end Record

end CutOverlaps.History.Tail
end

/-! A bit sets the final entropy without changing the state machine. The two reserved symbols are the two letters over the distinguished raw digit. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

variable [NeZero N] {quiet : R}

abbrev Bit := Fin 2
abbrev Offer (N : ℕ) := Raw N × Bit

def pack (N : ℕ) : Offer N ≃ Code N :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,raw_card,Fintype.card_fin,Fintype.card_fin,Nat.mul_comm])

def gate (N : ℕ) [NeZero N] : Finset (Code N) :=
  Finset.univ.image (fun i => pack N (star,i))

theorem gate_size (N : ℕ) [NeZero N] : (gate N).card = 2 := by
  have h : Function.Injective (fun i => pack N (star,i)) :=
    fun _ _ e => congrArg Prod.snd ((pack N).injective e)
  rw [gate,Finset.card_image_of_injective _ h,Finset.card_univ,Fintype.card_fin]

theorem gate_iff (z : Offer N) : pack N z ∈ gate N ↔ z.1 = star := by
  rw [gate,Finset.mem_image]
  constructor
  · rintro ⟨i,_,h⟩; exact congrArg Prod.fst ((pack N).injective h.symm)
  exact fun h => ⟨z.2,Finset.mem_univ _,congrArg (pack N) (Prod.ext h.symm rfl)⟩

def raw (a : Code N) := ((pack N).symm a).1

theorem raw_gate (a : Code N) : raw a = star ↔ a ∈ gate N := by
  rw [raw,←gate_iff,Equiv.apply_symm_apply]

def label (s : Node N quiet) (z : Offer N) : Letter N R := (pack N z,say s z.1)

theorem lawful (s : Node N quiet) (z : Offer N) : legal quiet (gate N) (label s z) := by
  intro h
  change say s z.1 = quiet
  rw [(gate_iff z).mp h,say_star]

def want (x : Letter N R) (h : legal quiet (gate N) x) : Request N quiet :=
  ⟨(raw x.1,x.2),fun e => h ((raw_gate x.1).mp e)⟩

theorem fulfill (x : Letter N R) (h : legal quiet (gate N) x) (w : List (Request N quiet)) :
    label (.read (want x h :: w)) ((pack N).symm x.1) = x := by
  simp [label,say,want,raw]

variable [Fintype R]

theorem consume (x : Letter N R) (h : legal quiet (gate N) x) (w : List (Request N quiet)) :
    step (.read (want x h :: w)) (raw x.1) = .read w := if_pos rfl

end Record

end CutOverlaps.History.Tail
end

/-! Reserve lower bounds for the invariant state masses before selecting the rare probabilities. The same lower bound works after a tick and after a switch. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction
namespace Record
universe u
variable {N J : ℕ} {ε τ χ : ℝ} {Ω : ℝ → ℝ} {R : Type u}

structure Plan (N : ℕ) where
  η : ℝ
  τ : ℝ
  Ω : ℝ → ℝ
  large : 5 ≤ N
  pos : 0 < η
  slim : η < 1/4
  budget : 0 < τ

namespace Plan
variable (p : Plan N)

theorem margin : 0 < 1-p.η := by linarith [p.slim]

def cap (x : ℝ) := min p.η (p.τ / (1+|p.Ω (1/x)|))

theorem cap_pos (x : ℝ) : 0 < p.cap x :=
  lt_min p.pos (div_pos p.budget (by positivity))

theorem cap_cost (x : ℝ) : p.cap x * p.Ω (1/x) ≤ p.τ := by
  refine le_trans (mul_le_mul_of_nonneg_left (show p.Ω (1/x) ≤ 1+|p.Ω (1/x)| by
    linarith [le_abs_self (p.Ω (1/x))]) (p.cap_pos x).le) ?_
  exact (le_div_iff₀ (by positivity : 0 < 1+|p.Ω (1/x)|)).mp (min_le_right _ _)

def reserve : ℕ → ℝ
  | 0 => 1-p.η
  | i+1 => reserve i * (if i = 0 then p.η else p.cap (reserve i)) / 3

theorem reserve_pos (i : ℕ) : 0 < p.reserve i := by
  induction i with
  | zero => exact p.margin
  | succ i ih =>
    rw [reserve]
    exact div_pos (mul_pos ih (by split; exact p.pos; exact p.cap_pos _)) (by norm_num)

variable [NeZero N] {quiet : R} [Fintype R]

def bound : Node N quiet → ℝ
  | .write i => p.reserve i
  | .read w => p.reserve (number w + 1)

theorem bound_pos (s : Node N quiet) : 0 < p.bound s := by
  cases s <;> exact p.reserve_pos _

def risk (s : Node N quiet) := if s = home then p.η else p.cap (p.bound s)

theorem risk_home : p.risk (home : Node N quiet) = p.η := if_pos rfl

theorem risk_pos (s : Node N quiet) : 0 < p.risk s := by
  unfold risk
  split
  · exact p.pos
  exact p.cap_pos _

theorem risk_le (s : Node N quiet) : p.risk s ≤ p.η := by
  unfold risk
  split
  · exact le_rfl
  exact min_le_left _ _

theorem risk_small (s : Node N quiet) : 0 < 1-p.risk s := by
  linarith [p.risk_le s,p.slim]

theorem charge {s : Node N quiet} (h : s ≠ home) :
    p.risk s * p.Ω (1/p.bound s) ≤ p.τ := by
  rw [risk,if_neg h]
  exact p.cap_cost _

theorem advance (i : ℕ) : p.reserve (i+1) =
    p.reserve i * p.risk (.write i : Node N quiet) / 3 := by
  rw [reserve]; simp [risk,home,bound]

end Plan

end Record

end CutOverlaps.History.Tail
end
