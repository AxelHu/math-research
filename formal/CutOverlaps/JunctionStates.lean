import CommonStates.HalfLines
import CommonStates.Separate
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import MobiusOverlaps.TotalErgodicity

/-! The reverse domination hypothesis alone allows forbidden words.
Use both half-line observations on the original two-sided path. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A X Y I : Type*} [MeasurableSpace A]

structure Law (A : Type*) [MeasurableSpace A] where
  μ : Measure (Path A)
  [prob : IsProbabilityMeasure μ]
  erg : Ergodic (shift 1) μ
  ac : μ ≪ joint μ 0

attribute [instance] Law.prob

abbrev Stream (A : Type*) := ℕ → A

def past (x : Path A) : Stream A := (CommonStates.Process.cut 0 x).1

def future (x : Path A) : Stream A := (CommonStates.Process.cut 0 x).2

theorem past_m : Measurable (past (A := A)) := (CommonStates.Process.m_cut 0).fst
theorem future_m : Measurable (future (A := A)) := (CommonStates.Process.m_cut 0).snd

omit [MeasurableSpace A] in
@[simp] theorem future_at (x : Path A) (i : ℕ) : future x i = x i := by
  simp [future,CommonStates.Process.cut]

namespace Law
variable (p : Law A)

theorem moves (n : ℕ) : MeasurePreserving (shift n) p.μ p.μ := by
  simpa only [shift_iterate,mul_one] using p.erg.toMeasurePreserving.iterate n

theorem moves_back (n : ℕ) : MeasurePreserving (shift (-(n:ℤ))) p.μ p.μ := by
  refine ⟨measurable_shift _,?_⟩
  have e := Measure.map_map (measurable_shift (-(n:ℤ))) (measurable_shift (n:ℤ)) (μ := p.μ)
  rwa [(p.moves n).map_eq,←shift_add,add_neg_cancel,shift_zero,Measure.map_id] at e

def pair := p.μ.map (CommonStates.Process.cut 0)

instance pair_prob : IsProbabilityMeasure p.pair :=
  Measure.isProbabilityMeasure_map (CommonStates.Process.m_cut _).aemeasurable

theorem domination : p.pair ≪ p.pair.fst.prod p.pair.snd := by
  have e : (joint p.μ 0).map (CommonStates.Process.cut 0) =
      p.pair.fst.prod p.pair.snd := by
    have z : CommonStates.Process.cut 0 ∘ splice 0 =
        (Prod.map past future : Path A × Path A → Stream A × Stream A) := by
      funext u
      apply Prod.ext <;> funext i
      · change splice 0 u (-(i:ℤ)-1) = u.1 (-(i:ℤ)-1)
        simp [splice,show -(i:ℤ)-1 < 0 by omega]
      change splice 0 u (0+i) = u.2 (0+i)
      simp [splice]
    rw [joint,Measure.map_map (CommonStates.Process.m_cut _) (measurable_splice _),z,
      ←Measure.map_prod_map p.μ p.μ past_m future_m,pair,Measure.fst,Measure.snd,
      Measure.map_map measurable_fst (CommonStates.Process.m_cut _),
      Measure.map_map measurable_snd (CommonStates.Process.m_cut _)]
    rfl
  rw [←e]
  exact p.ac.map (CommonStates.Process.m_cut _)

end Law

end CutOverlaps.History.Junction
end

/-! Countable common states for the actual trajectory. The labels
are integers. Only states of positive probability are used below. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A X Y I : Type*} [MeasurableSpace A]

namespace Law
variable (p : Law A) {s t : ℕ}

open CommonStates.Readout ProbabilityTheory

def left := (greatest p.pair).left
def right := (greatest p.pair).right
def state (x : Path A) := p.left (past x)
def cell (s : ℕ) := {x | p.state x = s}
def active := {s | p.μ (p.cell s) ≠ 0}

theorem left_m : Measurable p.left := (greatest p.pair).mLeft
theorem right_m : Measurable p.right := (greatest p.pair).mRight
theorem state_m : Measurable p.state := p.left_m.comp past_m
theorem cell_m (s : ℕ) : MeasurableSet (p.cell s) := p.state_m (measurableSet_singleton s)

theorem agree : ∀ᵐ x ∂p.μ, p.state x = p.right (future x) :=
  ae_of_ae_map (CommonStates.Process.m_cut _).aemeasurable (greatest p.pair).agree

theorem active_ae : ∀ᵐ x ∂p.μ, p.state x ∈ p.active := by
  have h : ∀ᵐ x ∂p.μ, ∀ s ∉ p.active, p.state x ≠ s := by
    apply ae_all_iff.mpr
    intro s
    by_cases hs : s ∈ p.active
    · exact Eventually.of_forall fun _ no => (no hs).elim
    have zero : p.μ (p.cell s) = 0 := not_not.mp hs
    exact (ae_iff.mpr (by simpa [cell] using zero) :
      ∀ᵐ x ∂p.μ, p.state x ≠ s).mono fun _ ne _ => ne
  exact h.mono fun _ hx => by_contra fun no => hx _ no rfl

theorem factor [MeasurableSpace X] [MeasurableEq X] {l r : Stream A → X}
    (ml : Measurable l) (mr : Measurable r)
    (h : ∀ᵐ x ∂p.μ, l (past x) = r (future x)) :
    ∃ g : ℕ → X, ∀ᵐ x ∂p.μ, l (past x) = g (p.state x) := by
  have pairwise : ∀ᵐ u ∂p.pair, l u.1 = r u.2 :=
    (ae_map_iff (CommonStates.Process.m_cut 0).aemeasurable
      (measurableSet_eq_fun (ml.comp measurable_fst) (mr.comp measurable_snd))).mpr h
  let b : CommonStates.Readout p.pair X := ⟨l,r,ml,mr,pairwise⟩
  obtain ⟨g,_,hg⟩ := greatest_factors p.domination b
  exact ⟨g,(ae_of_ae_map (CommonStates.Process.m_cut _).aemeasurable hg).mono
    fun _ hx => hx.1⟩

def atState (s : ℕ) := cond p.μ (p.cell s)

theorem at_prob (hs : s ∈ p.active) : IsProbabilityMeasure (p.atState s) :=
  cond_isProbabilityMeasure hs

theorem at_iff (s : ℕ) {P : Path A → Prop} :
    (∀ᵐ x ∂p.atState s, P x) ↔ ∀ᵐ x ∂p.μ, p.state x = s → P x := by
  unfold atState ProbabilityTheory.cond
  rw [Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr (measure_ne_top p.μ _)),
    ae_restrict_iff' (p.cell_m s)]
  rfl

theorem two_sides [MeasurableSpace X] [MeasurableSpace Y]
    (hs : s ∈ p.active) {l : Stream A → X} {r : Stream A → Y}
    (ml : Measurable l) (mr : Measurable r) :
    let w := (p.atState s).map (fun x => (l (past x),r (future x)))
    IsProbabilityMeasure w ∧ w ≪ w.fst.prod w.snd ∧ Trivial w := by
  have mass : p.pair ((greatest p.pair).level s) = p.μ (p.cell s) :=
    Measure.map_apply (CommonStates.Process.m_cut _) ((greatest p.pair).measurable_level s)
  have eq : (p.atState s).map (CommonStates.Process.cut 0) =
      cond p.pair ((greatest p.pair).level s) := by
    rw [atState,ProbabilityTheory.cond,ProbabilityTheory.cond,mass,Measure.map_smul]
    congr 1
    exact (Measure.restrict_map (CommonStates.Process.m_cut _)
      ((greatest p.pair).measurable_level s)).symm
  have h := induced p.pair p.domination s (mass.trans_ne hs) ml mr
  rw [←eq,Measure.map_map (ml.prodMap mr) (CommonStates.Process.m_cut _)] at h
  exact h

end Law

end CutOverlaps.History.Junction
end

/-! Visits in each direction follow directly from ergodicity.
The source only needs a reverse cut, with no mixing assumption. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A X Y I : Type*} [MeasurableSpace A]

namespace Law
variable (p : Law A) {s t : ℕ}

variable {S : Set (Path A)}

theorem saturation (h : MeasurableSet S) (live : p.μ S ≠ 0)
    (cover : shift 1 ⁻¹' S ⊆ S ∨ S ⊆ shift 1 ⁻¹' S) :
    ∀ᵐ x ∂p.μ, x ∈ S := by
  have all : S =ᵐ[p.μ] (∅ : Set (Path A)) ∨ S =ᵐ[p.μ] univ := by
    rcases cover with fwd|bwd
    · exact p.erg.ae_empty_or_univ_of_preimage_ae_le h.nullMeasurableSet
        (Eventually.of_forall fwd)
    exact p.erg.ae_empty_or_univ_of_ae_le_preimage h.nullMeasurableSet
      (Eventually.of_forall bwd)
  rw [ae_eq_empty,ae_eq_univ] at all
  exact ae_iff.mpr (all.resolve_left live)

theorem visit (h : MeasurableSet S) (live : p.μ S ≠ 0) :
    ∀ᵐ x ∂p.μ, ∃ n : ℕ, shift n x ∈ S := by
  let T := ⋃ n : ℕ, shift n ⁻¹' S
  have m : MeasurableSet T := MeasurableSet.iUnion fun n => measurable_shift _ h
  have sub : S ⊆ T := fun x hx => mem_iUnion.mpr ⟨0,by simpa⟩
  have closed : shift 1 ⁻¹' T ⊆ T := by
    intro x hx
    obtain ⟨n,e⟩ := mem_iUnion.mp (show shift 1 x ∈ T from hx)
    refine mem_iUnion.mpr ⟨n+1,?_⟩
    rw [mem_preimage,Nat.cast_succ,add_comm,shift_add]
    exact e
  exact (p.saturation m (ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr live)
    (measure_mono sub))) (.inl closed)).mono fun _ hx => mem_iUnion.mp hx

theorem visited (h : MeasurableSet S) (live : p.μ S ≠ 0) :
    ∀ᵐ x ∂p.μ, ∃ n : ℕ, shift (-(n:ℤ)) x ∈ S := by
  let T := ⋃ n : ℕ, shift (-(n:ℤ)) ⁻¹' S
  have m : MeasurableSet T := MeasurableSet.iUnion fun n => measurable_shift _ h
  have sub : S ⊆ T := fun x hx => mem_iUnion.mpr ⟨0,by simpa⟩
  have closed : T ⊆ shift 1 ⁻¹' T := by
    intro x hx
    obtain ⟨n,e⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨n+1,?_⟩
    change (shift (-((n+1:ℕ):ℤ)) ∘ shift 1) x ∈ S
    rw [←shift_add,
      show (1:ℤ) + -((n+1:ℕ):ℤ) = -(n:ℤ) by omega]
    exact e
  exact (p.saturation m (ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr live)
    (measure_mono sub))) (.inr closed)).mono fun _ hx => mem_iUnion.mp hx

end Law

end CutOverlaps.History.Junction
end

/-! One-sided events and the countable common factor. The
one-sided representatives here are everywhere constant on fibres.
Their agreement is only required almost surely. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A X Y I : Type*} [MeasurableSpace A]

structure Seen (f : Path A → Stream A) (S : Set (Path A)) : Prop where
  meas : MeasurableSet S
  fixed : ∀ x y, f x = f y → x ∈ S → y ∈ S

variable {f : Path A → Stream A} {S T : Set (Path A)}

theorem Seen.inter (a : Seen f S) (b : Seen f T) : Seen f (S ∩ T) :=
  ⟨a.meas.inter b.meas,fun x y e hx => ⟨a.fixed x y e hx.1,b.fixed x y e hx.2⟩⟩

theorem Seen.union [Countable I] {D : I → Set (Path A)} (a : ∀ i, Seen f (D i)) :
    Seen f (⋃ i, D i) := by
  refine ⟨MeasurableSet.iUnion (fun i => (a i).meas),?_⟩
  intro x y e hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨i,(a i).fixed x y e hi⟩

theorem Seen.all (f : Path A → Stream A) : Seen f univ :=
  ⟨MeasurableSet.univ,fun _ _ _ _ => trivial⟩

theorem Seen.stream (a : Seen f S) {g : Stream A → Path A} (mg : Measurable g)
    (id : ∀ z, f (g z) = z) : ∃ b : Stream A → Bool, Measurable b ∧ ∀ x, b (f x) = true ↔ x ∈ S := by
  let B := g ⁻¹' S
  have mb : MeasurableSet B := mg a.meas
  refine ⟨fun z => if z ∈ B then true else false,Measurable.ite mb measurable_const
    measurable_const,fun x => ?_⟩
  have eq : f x ∈ B ↔ x ∈ S :=
    ⟨a.fixed _ _ (id _),a.fixed _ _ (id _).symm⟩
  simp [eq]

theorem Law.prior (p : Law A) (s : ℕ) : Seen past (p.cell s) := by
  refine ⟨p.cell_m s,?_⟩
  intro x y eq hx
  exact (congrArg p.left eq).symm.trans hx

theorem Law.common (p : Law A) (h : Seen past S) (k : Seen future T)
    (eq : S =ᵐ[p.μ] T) :
    ∃ D : Set ℕ, ∀ᵐ x ∂p.μ, x ∈ S ↔ p.state x ∈ D := by
  let l := fun z : Stream A => fun j : ℤ => z (-j-1).toNat
  let r := fun z : Stream A => fun j : ℤ => z j.toNat
  have left : ∀ z, past (l z) = z := by
    intro z
    funext i
    change z (-(-(i:ℤ)-1)-1).toNat = _
    congr 1
    omega
  have right : ∀ z, future (r z) = z := by intro z; ext i; simp [r]
  obtain ⟨a,ma,ha⟩ := h.stream (g := l) (measurable_pi_lambda _ fun _ => measurable_pi_apply _) left
  obtain ⟨b,mb,hb⟩ := k.stream (g := r) (measurable_pi_lambda _ fun _ => measurable_pi_apply _) right
  have same : ∀ᵐ x ∂p.μ, a (past x) = b (future x) := by
    filter_upwards [eq] with x hx
    exact Bool.eq_iff_iff.mpr ((ha x).trans ((iff_of_eq hx).trans (hb x).symm))
  obtain ⟨g,hg⟩ := p.factor ma mb same
  refine ⟨{s | g s = true},?_⟩
  filter_upwards [hg] with x hx
  exact (ha x).symm.trans (iff_of_eq (congrArg (· = true) hx))

end CutOverlaps.History.Junction
end

/-! There is high probability of a visit in an interval of fixed
length, regardless of the starting time. No uniform mixing is used. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A X Y I : Type*} [MeasurableSpace A]

namespace Law
variable (p : Law A) {s t : ℕ}

open scoped symmDiff
variable {S T : Set (Path A)} {ε : ℝ}

theorem shift_mass (h : MeasurableSet S) (n : ℕ) :
    p.μ.real (shift n ⁻¹' S) = p.μ.real S := by
  rw [measureReal_def,←Measure.map_apply (measurable_shift _) h,(p.moves n).map_eq,measureReal_def]

theorem finite_window (hS : MeasurableSet S) (pos : 0 < ε) :
    ∃ T : Set (Path A), MeasurableSet T ∧ (∃ m, Window m T) ∧ p.μ.real (T ∆ S) < ε := by
  have cover : ∃ D : Set (Set (Path A)), D.Countable ∧
      D ⊆ measurableCylinders (fun _ : ℤ => A) ∧ p.μ (⋃₀ D)ᶜ = 0 := by
    refine ⟨{univ},countable_singleton _,singleton_subset_iff.mpr
      (univ_mem_measurableCylinders _),?_⟩
    simp
  obtain ⟨T,hT,small⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (cylinder_ring A) cover generateFrom_measurableCylinders.symm hS
      (ENNReal.ofReal_pos.mpr pos)
  have h := cylinder_window hT
  exact ⟨T,h.1,h.2,ENNReal.toReal_lt_of_lt_ofReal small⟩

def miss (S : Set (Path A)) (n : ℕ) := (⋃ i : Fin n, shift i.val ⁻¹' S)ᶜ

theorem miss_m (hS : MeasurableSet S) (n : ℕ) : MeasurableSet (miss S n) :=
  (MeasurableSet.iUnion fun _ => measurable_shift _ hS).compl

theorem certain (hS : MeasurableSet S) (live : p.μ S ≠ 0) (pos : 0 < ε) :
    ∃ n : ℕ, p.μ.real (miss S n) < ε := by
  have down : Antitone (miss S) := by
    intro n m le
    apply compl_subset_compl.mpr
    exact iUnion_mono' (fun i => ⟨i.castLE le,Subset.rfl⟩)
  have nul : p.μ (⋂ n, miss S n) = 0 := by
    apply measure_mono_null _ (ae_iff.mp (p.visit hS live))
    intro x hx
    rintro ⟨n,hn⟩
    exact mem_iInter.mp hx (n+1) (mem_iUnion.mpr ⟨Fin.last n,hn⟩)
  have tend := tendsto_measure_iInter_atTop
    (fun n => (miss_m hS n).nullMeasurableSet) down ⟨0,measure_ne_top p.μ _⟩
  rw [nul] at tend
  obtain ⟨n,le⟩ := (tend.eventually_lt_const (ENNReal.ofReal_pos.mpr pos)).exists
  exact ⟨n,ENNReal.toReal_lt_of_lt_ofReal le⟩

theorem eventually_future {m : ℤ} (h : MeasurableSet T) (window : Window m T)
    (n : ℕ) (high : m ≤ n) : Seen future (shift n ⁻¹' T) := by
  refine ⟨measurable_shift _ h,?_⟩
  intro x y eq hx
  apply (window (shift n x) (shift n y) ?_).mp hx
  intro j low _
  have e := congrFun eq (j+n).toNat
  simpa only [shift,future_at,Int.toNat_of_nonneg (by omega : 0 ≤ j+n)] using e

end Law

end CutOverlaps.History.Junction
end

/-! Paths of the state graph are not assumed admissible. An arrival
event records a single realized string ending at the current cut. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A X Y I : Type*} [MeasurableSpace A]

variable {S T : Set (Path A)} {w u : List A} {x y : Path A} {n m : ℕ}

def chunk (n : ℕ) (x : Path A) := List.ofFn (fun i : Fin n => x i)

def arrival (S : Set (Path A)) (w : List A) :=
  {x | shift (-(w.length:ℤ)) x ∈ S ∧ chunk w.length (shift (-(w.length:ℤ)) x) = w}

omit [MeasurableSpace A] in
@[simp] theorem length_chunk (n : ℕ) (x : Path A) : (chunk n x).length = n := List.length_ofFn

omit [MeasurableSpace A] in
theorem chunk_add (n m : ℕ) (x : Path A) :
    chunk (n+m) x = chunk n x ++ chunk m (shift n x) := by
  simp [chunk,List.ofFn_add,shift,add_comm]

omit [MeasurableSpace A] in
theorem chunk_one (x : Path A) : chunk 1 x = [x 0] := by simp [chunk,List.ofFn_succ]

omit [MeasurableSpace A] in
theorem add_at (a b : ℤ) (x : Path A) : shift a (shift b x) = shift (b+a) x := by
  rw [shift_add]
  rfl

omit [MeasurableSpace A] in
theorem back (n : ℕ) (x : Path A) :
    shift (-(n:ℤ)) (shift n x) = x := by simp [add_at]

omit [MeasurableSpace A] in
theorem ahead (n : ℕ) (x : Path A) :
    shift n (shift (-(n:ℤ)) x) = x := by simp [add_at]

omit [MeasurableSpace A] in
theorem arrives (n : ℕ) (hx : x ∈ S) : shift n x ∈ arrival S (chunk n x) := by
  simp [arrival,hx,back]

omit [MeasurableSpace A] in
theorem arrives_add (hx : x ∈ arrival S w) (n : ℕ) :
    shift n x ∈ arrival S (w ++ chunk n x) := by
  have e : shift (-(((w ++ chunk n x).length:ℕ):ℤ)) (shift n x) = shift (-w.length:ℤ) x := by
    rw [add_at,List.length_append,length_chunk,Nat.cast_add]
    congr 1
    omega
  change _ ∧ _
  rw [e,List.length_append,length_chunk,chunk_add,ahead,hx.2]
  exact ⟨hx.1,rfl⟩

omit [MeasurableSpace A] in
theorem same_before (h : past x = past y) {j : ℤ} (neg : j < 0) : x j = y j := by
  have e := congrFun h (-j-1).toNat
  change x (-((-j-1).toNat:ℤ)-1) = y (-((-j-1).toNat:ℤ)-1) at e
  rwa [show -((-j-1).toNat:ℤ)-1 = j by omega] at e

variable [MeasurableSingletonClass A] [Countable A]

theorem chunk_m (n : ℕ) (P : List A → Prop) : MeasurableSet {x | P (chunk n x)} := by
  have e : chunk (A := A) n = List.ofFn ∘ block 0 n := by
    funext x
    apply congrArg List.ofFn
    funext i
    simp [block]
  rw [e]
  exact measurable_block 0 n (Set.to_countable {w | P (List.ofFn w)}).measurableSet

theorem chunk_seen (n : ℕ) (P : List A → Prop) : Seen future {x | P (chunk n x)} := by
  refine ⟨chunk_m _ _,?_⟩
  intro x y e hx
  have eq : chunk n x = chunk n y := by
    apply congrArg List.ofFn
    funext i
    simpa using congrFun e i.val
  change P (chunk n y)
  rwa [←eq]

theorem Seen.arrival (h : Seen past S) (w : List A) :
    Seen past (Junction.arrival S w) := by
  refine ⟨(measurable_shift _ h.meas).inter
    (measurable_shift _ (chunk_m w.length (· = w))),?_⟩
  intro x y e hx
  refine ⟨h.fixed _ _ ?_ hx.1,Eq.trans ?_ hx.2⟩
  · funext i
    exact same_before e (by omega)
  · apply congrArg List.ofFn
    funext i
    exact same_before e.symm (by omega)

end CutOverlaps.History.Junction
end

/-! Visibility up to errors of arbitrarily small probability
gives a single almost surely correct one-sided reader. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A X Y I : Type*} [MeasurableSpace A]

namespace Law
variable (p : Law A) {s t : ℕ}

open scoped symmDiff
variable {S T : Set (Path A)} {ε : ℝ}

theorem exact_reader {f : Path A → Stream A}
    (approx : ∀ ε : ℝ, 0 < ε → ∃ U, Seen f U ∧ p.μ.real (U ∆ T) ≤ ε) :
    ∃ U, Seen f U ∧ T =ᵐ[p.μ] U := by
  choose U reader cost using fun n : ℕ =>
    approx ((1/2:ℝ)^n) (by positivity)
  have sm : Summable fun n => p.μ.real (U n ∆ T) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) cost
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have eventually : ∀ᵐ x ∂p.μ, ∀ᶠ n in atTop, x ∉ U n ∆ T := by
    apply ae_eventually_notMem
    have eq := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) sm
    simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at eq
    rw [←eq]
    exact ENNReal.ofReal_ne_top
  refine ⟨liminf U atTop,⟨MeasurableSet.measurableSet_liminf (fun n => (reader n).meas),?_⟩,?_⟩
  · intro x y same hx
    exact mem_liminf_iff_eventually_mem.mpr
      ((mem_liminf_iff_eventually_mem.mp hx).mono fun n => (reader n).fixed _ _ same)
  filter_upwards [eventually] with x hx
  apply propext
  change x ∈ T ↔ x ∈ liminf U atTop
  rw [mem_liminf_iff_eventually_mem]
  constructor
  · intro h
    exact hx.mono fun _ no => by_contra fun e => no (mem_symmDiff.mpr (Or.inr ⟨h,e⟩))
  intro h
  obtain ⟨n,hn,good⟩ := (h.and hx).exists
  exact by_contra fun e => good (mem_symmDiff.mpr (Or.inl ⟨hn,e⟩))

theorem chances (h : MeasurableSet S) (m : MeasurableSet T) (k n : ℕ) :
    p.μ.real (⋃ i : Fin n, shift ((k+i.val:ℕ):ℤ) ⁻¹' (T ∆ S)) ≤ n * p.μ.real (T ∆ S) := by
  refine (measureReal_iUnion_fintype_le _).trans_eq ?_
  simp only [p.shift_mass (m.symmDiff h),Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]

end Law

end CutOverlaps.History.Junction
end

/-! If the answer is readable from the future whenever a specified
positive event is encountered, then it is readable from the future
almost surely. The encounter itself need not be future measurable. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A X Y I : Type*} [MeasurableSpace A]

namespace Law
variable (p : Law A) {s t : ℕ}

open scoped symmDiff
variable {S T : Set (Path A)} {ε : ℝ}

theorem visible (hS : MeasurableSet S) (live : p.μ S ≠ 0)
    (predict : ∀ n : ℕ, ∃ V, Seen future V ∧
      ∀ᵐ x ∂p.μ, shift n x ∈ S → (x ∈ V ↔ x ∈ T)) :
    ∃ U, Seen future U ∧ T =ᵐ[p.μ] U := by
  choose V seen right using predict
  have all : ∀ᵐ x ∂p.μ, ∀ n : ℕ, shift n x ∈ S → (x ∈ V n ↔ x ∈ T) :=
    ae_all_iff.mpr right
  apply p.exact_reader
  intro ε pos
  obtain ⟨n,near⟩ := p.certain hS live (half_pos pos)
  obtain ⟨W,wm,⟨m,window⟩,fine⟩ := p.finite_window hS
    (div_pos (half_pos pos) (by positivity : (0:ℝ) < n+1))
  let k := m.toNat
  let U := ⋃ i : Fin n, (shift ((k+i.val:ℕ):ℤ) ⁻¹' W) ∩ V (k+i.val)
  have test : Seen future U := by
    apply Seen.union
    intro i
    exact (eventually_future wm window _ (by dsimp only [k]; omega)).inter (seen _)
  let D := ⋃ i : Fin n, shift ((k+i.val:ℕ):ℤ) ⁻¹' (W ∆ S)
  let B := (shift k ⁻¹' miss S n) ∪ D
  have rare : U ∆ T ≤ᵐ[p.μ] B := by
    filter_upwards [all] with x hx
    intro bad
    by_contra no
    have clean (i : Fin n) : shift ((k+i.val:ℕ):ℤ) x ∈ W ↔
        shift ((k+i.val:ℕ):ℤ) x ∈ S := by
      have outside : shift ((k+i.val:ℕ):ℤ) x ∉ W ∆ S :=
        fun h => no (Or.inr (mem_iUnion.mpr ⟨i,h⟩))
      exact ⟨fun h => by_contra fun ne => outside (mem_symmDiff.mpr (Or.inl ⟨h,ne⟩)),
        fun h => by_contra fun ne => outside (mem_symmDiff.mpr (Or.inr ⟨h,ne⟩))⟩
    change x ∈ U ∆ T at bad
    rcases mem_symmDiff.mp bad with ⟨w,a⟩|⟨a,w⟩
    · obtain ⟨i,b,e⟩ := mem_iUnion.mp w
      exact a ((hx _ ((clean i).mp b)).mp e)
    have hit : shift k x ∈ (⋃ i : Fin n, shift i.val ⁻¹' S) :=
      by_contra fun h => no (Or.inl h)
    obtain ⟨i,b⟩ := mem_iUnion.mp hit
    have good : shift ((k+i.val:ℕ):ℤ) x ∈ S := by rw [Nat.cast_add,shift_add]; exact b
    exact w (mem_iUnion.mpr ⟨i,(clean i).mpr good,(hx _ good).mpr a⟩)
  refine ⟨U,test,(ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae rare)).trans ?_⟩
  have pay := (lt_div_iff₀ (by positivity : (0:ℝ) < n+1)).mp fine
  have b : p.μ.real D ≤ n * p.μ.real (W ∆ S) := p.chances hS wm _ _
  have sum := measureReal_union_le (μ := p.μ) (shift k ⁻¹' miss S n) D
  rw [p.shift_mass (miss_m hS n)] at sum
  exact sum.trans (by linarith only [near,pay,b,show 0 ≤ p.μ.real (W ∆ S) from measureReal_nonneg])

end Law

end CutOverlaps.History.Junction
end

/-! Positive routes, including the empty word, at actual visits.
A fixed past event may replace the initial or terminal state. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A X Y I : Type*} [MeasurableSpace A]

variable {S T : Set (Path A)} {w u : List A} {x y : Path A} {n m : ℕ}

namespace Law
variable (p : Law A) {s t : ℕ}

def route (S T : Set (Path A)) (w : List A) := p.μ (arrival S w ∩ T) ≠ 0

def edge (s : ℕ) (a : A) (t : ℕ) := p.route (p.cell s) (p.cell t) [a]

theorem witness (h : p.μ S ≠ 0) {P : Path A → Prop} (ae : ∀ᵐ x ∂p.μ, P x) :
    ∃ x ∈ S, P x := by
  by_contra! bad
  exact h (measure_mono_null (fun x hx => bad x hx) (ae_iff.mp ae))

theorem occurs (S : Set (Path A)) : ∀ᵐ x ∂p.μ, x ∈ S → p.μ S ≠ 0 := by
  by_cases h : p.μ S = 0
  · filter_upwards [show ∀ᵐ x ∂p.μ, x ∉ S from ae_iff.mpr (by simpa using h)] with _ no
    exact fun here => (no here).elim
  exact Eventually.of_forall fun _ _ => h

variable [Countable A]

theorem witnessed (S T : Set (Path A)) :
    ∀ᵐ x ∂p.μ, ∀ w, x ∈ arrival S w → x ∈ T → p.route S T w :=
  ae_all_iff.mpr fun w => (p.occurs (arrival S w ∩ T)).mono fun _ good hs ht => good ⟨hs,ht⟩

theorem extend (S T : Set (Path A)) :
    ∀ᵐ x ∂p.μ, ∀ n : ℕ, shift n x ∈ T → ∀ w, x ∈ arrival S w →
      p.route S T (w ++ chunk n x) := by
  apply ae_all_iff.mpr
  intro n
  have h := (p.moves n).quasiMeasurePreserving.ae (p.witnessed S T)
  exact h.mono fun _ ok ht _ hx => ok _ (arrives_add hx n) ht

omit [Countable A] in
theorem reached (h : MeasurableSet S) (live : p.μ S ≠ 0) :
    ∀ᵐ x ∂p.μ, ∃ w, x ∈ arrival S w := by
  filter_upwards [p.visited h live] with x hx
  obtain ⟨n,here⟩ := hx
  exact ⟨_,by simpa only [ahead] using arrives n here⟩

theorem connected (h : MeasurableSet S) (s : p.μ S ≠ 0) (t : p.μ T ≠ 0) :
    ∃ w, p.route S T w := by
  obtain ⟨x,ht,⟨w,hw⟩,ok⟩ := p.witness t ((p.reached h s).and (p.witnessed S T))
  exact ⟨w,ok w hw ht⟩

end Law

end CutOverlaps.History.Junction
end

/-! A return invariant object has two descriptions. One uses the
most recent visit in the past, the other a later visit. The earlier
event need not be visible on the future half-line. Only the object
itself must agree on every realized excursion. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A X Y I : Type*} [MeasurableSpace A]

variable {S T : Set (Path A)} {w u : List A} {x y : Path A} {n m : ℕ}

namespace Law
variable (p : Law A) {s t : ℕ}

variable [Countable A] [MeasurableSingletonClass A]

theorem classify (h : Seen past S) (g : List A → X)
    (tests : ∀ u, ∃ E, Seen future E ∧ ∀ᵐ x ∂p.μ, ∀ w, x ∈ arrival S w →
      (x ∈ E ↔ g w = g u))
    (live : p.μ S ≠ 0) :
    ∃ l : ℕ → X, ∀ᵐ x ∂p.μ, ∀ w, x ∈ arrival S w → g w = l (p.state x) := by
  have each (u : List A) : ∃ D : Set ℕ, ∀ᵐ x ∂p.μ, ∀ w, x ∈ arrival S w →
      (p.state x ∈ D ↔ g w = g u) := by
    obtain ⟨E,m,ok⟩ := tests u
    let B := ⋃ w : {w // g w = g u}, arrival S w.val
    have prior : Seen past B := Seen.union fun _ => h.arrival _
    have agree : B =ᵐ[p.μ] E := by
      filter_upwards [ok,p.reached h.meas live] with x hx visit
      apply propext
      change x ∈ B ↔ x ∈ E
      constructor
      · intro here
        obtain ⟨w,hw⟩ := mem_iUnion.mp here
        exact (hx _ hw).mpr w.property
      obtain ⟨w,hw⟩ := visit
      intro he
      exact mem_iUnion.mpr ⟨⟨w,(hx _ hw).mp he⟩,hw⟩
    obtain ⟨D,key⟩ := p.common prior m agree
    refine ⟨D,?_⟩
    filter_upwards [ok,agree,key] with x hx same knows
    exact fun w hw => knows.symm.trans ((iff_of_eq same).trans (hx w hw))
  choose D read using each
  let f := fun s => if h : ∃ u, s ∈ D u then g h.choose else g []
  refine ⟨f,?_⟩
  filter_upwards [ae_all_iff.mpr read] with x hx
  intro w hw
  have hit : ∃ u, p.state x ∈ D u := ⟨w,(hx w w hw).mpr rfl⟩
  dsimp only [f]
  rw [dif_pos hit]
  exact (hx _ w hw).mp hit.choose_spec

theorem descend (h : Seen past S) (live : p.μ S ≠ 0) (g k : List A → X)
    (sync : ∀ w u, p.route S S (w ++ u) → g w = k u) :
    ∃ l : ℕ → X, ∀ᵐ x ∂p.μ, ∀ w, x ∈ arrival S w → g w = l (p.state x) := by
  have good : ∀ᵐ x ∂p.μ, ∀ n : ℕ, shift n x ∈ S →
      ∀ w, x ∈ arrival S w → g w = k (chunk n x) :=
    (p.extend S S).mono fun _ e n hn w hw => sync _ _ (e n hn w hw)
  refine p.classify h g ?_ live
  intro u
  let B := ⋃ w : {w // g w = g u}, arrival S w.val
  have read : ∀ᵐ x ∂p.μ, ∀ w, x ∈ arrival S w → (x ∈ B ↔ g w = g u) := by
    filter_upwards [good,p.visit h.meas live] with x hx visit
    obtain ⟨n,hn⟩ := visit
    intro w hw
    constructor
    · intro here
      obtain ⟨v,hv⟩ := mem_iUnion.mp here
      exact (hx n hn _ hw).trans ((hx n hn _ hv).symm.trans v.property)
    exact fun e => mem_iUnion.mpr ⟨⟨w,e⟩,hw⟩
  have predict (n : ℕ) := chunk_seen n (fun z => k z = g u)
  have seen : ∃ E, Seen future E ∧ B =ᵐ[p.μ] E := by
    apply p.visible h.meas live
    intro n
    refine ⟨_,predict n,?_⟩
    filter_upwards [read,good,p.reached h.meas live] with x hx ok visit
    obtain ⟨w,hw⟩ := visit
    intro hs
    rw [←ok n hs w hw,hx w hw]
  obtain ⟨E,e,eq⟩ := seen
  refine ⟨E,e,?_⟩
  filter_upwards [read,eq] with x hx same
  exact fun w hw => (iff_of_eq same.symm).trans (hx w hw)

end Law

end CutOverlaps.History.Junction
end
