import CutOverlaps.HistoryScanComplete

/-! The packet law in §5.5.1. Independent clock, arbitrary joint front and back. Equality is required only in law of spelled words, so auxiliary record information may be correlated with every cut. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {q : Pack A} {b : A} {s h N : ℕ}

def timed (i : A) {X : Type} (u v : X → List A) (w : X × Fin (h+1)) : List A :=
  (u w.1 ++ List.replicate w.2.val i) ++ v w.1

structure Dial (q : Pack A) (i : A) (h : ℕ) where
  X : Type
  [space : MeasurableSpace X]
  [atoms : MeasurableSingletonClass X]
  [finite : Fintype X]
  [live : Nonempty X]
  μ : Measure X
  [prob : IsProbabilityMeasure μ]
  full : ∀ x, 0 < μ.real {x}
  front : X → List A
  back : X → List A
  law : ∀ T : Set (List A),
    (μ.prod (coin (h+1))).real (timed i front back ⁻¹' T) = q.ν.real (q.word ⁻¹' T)

attribute [instance] Dial.space Dial.atoms Dial.finite Dial.live Dial.prob

def representative (q : Pack A) (w : List A) : q.R := Function.invFun q.word w
def normalized (q : Pack A) (a : q.R) := representative q (q.word a)
abbrev compressed (q : Pack A) := q.ν.map (normalized q)

instance (q : Pack A) : IsProbabilityMeasure (compressed q) :=
  Measure.isProbabilityMeasure_map (measurable_of_finite _).aemeasurable

theorem normalized_word (q : Pack A) (a : q.R) :
    q.word (normalized q a) = q.word a := Function.invFun_eq (Set.mem_range_self _)

namespace Dial

variable (p : Dial q i h)

abbrev Wheel := p.X × Fin (h+1)
abbrev law₁ : Measure p.Wheel := p.μ.prod (coin (h+1))
abbrev joint (m : ℕ) : Measure (Word p.Wheel m) := Measure.pi fun _ : Fin m => p.law₁

def read (w : p.Wheel) := representative q (timed i p.front p.back w)

theorem word (w : p.Wheel) :
    q.word (p.read w) = (p.front w.1 ++ List.replicate w.2.val i) ++ p.back w.1 := by
  apply Function.invFun_eq
  let W := timed i p.front p.back w
  have cost : 0 < p.law₁.real {w} := by
    rw [show ({w} : Set p.Wheel) = ({w.1} : Set p.X) ×ˢ {w.2} by simp,
      law₁,measureReal_prod_prod]
    apply mul_pos (p.full _)
    have cost (n : ℕ) (a : Fin n) : (coin n).real {a} = (n:ℝ)⁻¹ := by
      rw [measureReal_def,coin,uniformOn_univ]
      simp
    rw [cost]
    positivity
  have pos := cost.trans_le (measureReal_mono
    (show {w} ⊆ timed i p.front p.back ⁻¹' {W} from singleton_subset_iff.mpr rfl))
  rw [law₁,p.law] at pos
  obtain ⟨a,ha⟩ := nonempty_of_measure_ne_zero (show q.ν (q.word ⁻¹' {W}) ≠ 0 by
    intro zero
    rw [measureReal_def,zero,ENNReal.toReal_zero] at pos
    exact (lt_irrefl _ pos))
  exact ⟨a,ha⟩

theorem read_preserving : MeasurePreserving p.read p.law₁ (compressed q) := by
  have meas : Measurable p.read := measurable_of_finite _
  refine ⟨meas,Measure.ext_of_singleton fun a => ?_⟩
  rw [Measure.map_apply meas (measurableSet_singleton _),compressed,
    Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (p.law (representative q ⁻¹' {a}))

end Dial

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! A fixed initial marker suffices, even with arbitrary further letters before the clock. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {q : Pack A} {b : A} {s h N : ℕ}

open Scan.Frame
local notation "W" => RealMultipliers.word φ
variable {z : ℂ} {B : ℝ} {D₀ : ℕ}
variable [Fintype A] (g : Ground F K D I V i r) (m₀ : Marker φ K b z)
include g m₀

theorem closer (s : ℕ) (k : Fin D₀) (d : D₀ ≤ s) (T : List A) :
    dist (W (mark i b s k.val ++ T) 0) (node r z D₀ k) ≤
      g.data.maximum * g.data.ρ^s * (2*g.C) := by
  have hz := g.base.sys.sub (interior_subset (g.base.sub m₀.1))
  have ht := g.base.sys.sub (g.stays T g.origin)
  have len : (mark i b s k.val).length = s := by simp [mark]; omega
  rw [RealMultipliers.word_append,Function.comp_apply,←m₀.at_point g s k]
  refine (g.lipschitz _ hz ht).1.trans ?_
  have sm := shrink g (mark i b s k.val) hz
  rw [len] at sm
  have dm : dist (W T 0) z ≤ 2*g.C :=
    (dist_le_norm_add_norm _ _).trans (by linarith only [g.boundV ht,g.boundV hz])
  exact mul_le_mul (mul_le_mul_of_nonneg_left sm (zero_le_one.trans g.data.large))
    dm dist_nonneg (mul_nonneg (zero_le_one.trans g.data.large)
      (pow_nonneg g.data.small.1.le _))

theorem marks_all (D₀ : ℕ) (pb : 0 < B) :
    ∀ᶠ s : ℕ in atTop, D₀ ≤ s ∧
    ∀ P Q : List A, ∀ E > 0, Close φ I P Q B E → ∀ k : Fin D₀,
      E/2 ≤ dist (W Q (node r z D₀ k)) (W P (node r z D₀ k)) →
      ∀ T : List A, Scan.Frame.Gap φ I (P ++ (mark i b s k.val ++ T)) (Q ++ (mark i b s k.val ++ T)) (1/4) B E := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one g.data.small.1.le g.data.small.2
  have u : Tendsto (fun s : ℕ => B*(g.data.maximum * g.data.ρ^s * (2*g.C))) atTop (𝓝 0) := by
    simpa using ((h.const_mul g.data.maximum).mul_const (2*g.C)).const_mul B
  filter_upwards [eventually_ge_atTop D₀,u.eventually_lt_const
    (by norm_num : (0:ℝ)<1/4)] with s large fine
  refine ⟨large,?_⟩
  intro P Q E pe close k node_gap T
  let U := mark i b s k.val ++ T
  have eq (x) : Scan.Frame.difference φ (P ++ U) (Q ++ U) x = Scan.Frame.difference φ P Q (W U x) := by
    simp only [Scan.Frame.difference,RealMultipliers.word_append,Function.comp_apply]
  have zero := g.stays U g.origin
  have scale := mul_pos pb pe
  constructor
  · have cap := (close.2 _ (m₀.location g k) _ zero).trans
      (mul_le_mul_of_nonneg_left ((dist_comm _ _).le.trans (closer g m₀ s k large T)) scale.le)
    rw [dist_eq_norm] at node_gap
    have lo : E/2 ≤ ‖Scan.Frame.difference φ P Q (node r z D₀ k)‖ := node_gap
    have h := norm_le_norm_sub_add (Scan.Frame.difference φ P Q (node r z D₀ k))
      (Scan.Frame.difference φ P Q (W U 0))
    rw [eq]
    linarith only [h,cap,lo,mul_lt_mul_of_pos_right fine pe]
  · rw [eq,Scan.Frame.difference,←dist_eq_norm]
    exact close.1 _ zero
  intro x hx
  rw [eq,eq]
  refine (close.2 _ (g.stays U hx) _ zero).trans (mul_le_mul_of_nonneg_left ?_ scale.le)
  rw [←dist_zero_right x]
  exact g.weak U (g.base.sys.sub hx) g.center

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! Cyclic shifts of independent uniform clocks preserve the word law. Canonical representatives retain all auxiliary randomness relevant to a spelled row. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {q : Pack A} {b : A} {s h N : ℕ}

abbrev normalizedLaw (q : Pack A) (m : ℕ) : Measure (Word q.R m) :=
  Measure.pi fun _ : Fin m => compressed q

theorem normalize_row (q : Pack A) (m : ℕ) :
    MeasurePreserving (fun w : Word q.R m => normalized q ∘ w)
      (Scan.law q m) (normalizedLaw q m) := by
  rw [Scan.law,Clock.row,Clock.row_pi]
  exact Clock.repeat_map (show MeasurePreserving (normalized q) q.ν (compressed q) from
    ⟨measurable_of_finite _,rfl⟩) m

theorem row_law (q : Pack A) (m : ℕ) (T : Set (Word q.R m))
    (stable : ∀ u v, q.row u = q.row v → (u ∈ T ↔ v ∈ T)) :
    (normalizedLaw q m).real T = (Scan.law q m).real T := by
  let f : Word q.R m → Word q.R m := fun w : Word q.R m => normalized q ∘ w
  have eq : f ⁻¹' T = T := by
    ext w
    apply stable
    simp only [Pack.row,f,Function.comp_apply,normalized_word]
  have mp := normalize_row q m
  rw [←mp.map_eq,measureReal_def,Measure.map_apply mp.measurable
    (Set.toFinite T).measurableSet]
  change (Scan.law q m).real (f ⁻¹' T) = _
  exact congrArg (Scan.law q m).real eq

namespace Dial
variable (p : Dial q i h)

def roll (t : Fin (h+1)) (w : p.Wheel) : p.Wheel := (w.1,w.2+t)

theorem roll_preserving (t : Fin (h+1)) : MeasurePreserving (p.roll t) p.law₁ p.law₁ := by
  have meas : Measurable (p.roll t) := measurable_of_finite _
  refine ⟨meas,Measure.ext_of_singleton fun z => ?_⟩
  have pre : p.roll t ⁻¹' {z} = ({z.1} : Set p.X) ×ˢ {z.2-t} := by
    ext x
    change p.roll t x = z ↔ x.1 = z.1 ∧ x.2 = z.2-t
    rw [eq_sub_iff_add_eq]
    simp [roll,Prod.ext_iff]
  have shape : ({z} : Set p.Wheel) = ({z.1} : Set p.X) ×ˢ {z.2} := by simp
  have same : coin (h+1) {z.2-t} = coin (h+1) {z.2} := by simp [coin,uniformOn_univ]
  rw [Measure.map_apply meas (measurableSet_singleton _),pre,shape,law₁,
    Measure.prod_prod,Measure.prod_prod,same]

def spin (j : Fin m → Fin (h+1)) (w : Word p.Wheel m) : Word q.R m :=
  fun t => p.read (p.roll (j t) (w t))

theorem spin_preserving (j : Fin m → Fin (h+1)) :
    MeasurePreserving (p.spin j) (p.joint m) (normalizedLaw q m) := by
  let f := fun k => p.read ∘ p.roll (j k)
  let d := fun _ : Fin m => p.law₁
  have mp (k : Fin m) : MeasurePreserving (f k) p.law₁ (compressed q) :=
    p.read_preserving.comp (p.roll_preserving (j k))
  have ind : iIndepFun (fun k (w : Word p.Wheel m) => f k (w k)) (Measure.pi d) :=
    iIndepFun_pi (μ := d) (X := f) fun k => (mp k).measurable.aemeasurable
  have test (k : Fin m) :
      MeasurePreserving (fun w : Word p.Wheel m => f k (w k)) (Measure.pi d) (compressed q) :=
    (mp k).comp (measurePreserving_eval d k)
  refine ⟨measurable_pi_lambda _ (fun k => (test k).measurable),?_⟩
  have a := (iIndepFun_iff_map_fun_eq_pi_map
    (fun k => (test k).measurable.aemeasurable)).mp ind
  simp_rw [(test _).map_eq] at a
  exact a

end Dial

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! Every fixed marker prefix has a probability independent of the marker length. The two nonclock words may be arbitrarily dependent. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Pack A} {i : A} {s h : ℕ}

theorem uniform_mass {X : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (T : Set X) :
    (uniformOn (univ : Set X)).real T = (T.toFinset.card:ℝ) / Fintype.card X := by
  have c : Measure.count T = (T.toFinset.card:ℝ≥0∞) := by
    simpa only [Set.coe_toFinset] using Measure.count_apply_finset T.toFinset
  rw [measureReal_def,uniformOn_univ,c,ENNReal.toReal_div,ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

def starts (u : List A) (v : List A) := ∃ r, v = u ++ r

theorem prefix_mass (u : List A) (long : u.length ≤ s) :
    ((Fintype.card A:ℝ)^u.length)⁻¹ ≤
      (uniformOn (univ : Set (Word A s))).real {x | starts u (List.ofFn x)} := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le long
  let embed : Word A k ↪ Word A (u.length+k) :=
    { toFun := fun z => Fin.append u.get z
      inj' := by
        intro x y h
        funext j
        simpa only [Fin.append_right] using congrFun h (Fin.natAdd u.length j) }
  let T := {x : Word A (u.length+k) | starts u (List.ofFn x)}
  have inT (y : Word A k) : embed y ∈ T := by
    refine ⟨List.ofFn y,?_⟩
    change List.ofFn (Fin.append u.get y) = _
    rw [List.ofFn_add]
    have left : (fun j : Fin u.length =>
        Fin.append u.get y (Fin.castLE (Nat.le_add_right _ _) j)) = u.get :=
      funext fun j => Fin.append_left u.get y j
    simp only [left,Fin.append_right,List.ofFn_get]
  have many : Fintype.card (Word A k) ≤ T.toFinset.card := by
    have sub : Finset.univ.map embed ⊆ T.toFinset := by
      intro _ h
      obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp h
      exact Set.mem_toFinset.mpr (inT y)
    simpa using Finset.card_le_card sub
  rw [uniform_mass]
  apply le_trans _ (div_le_div_of_nonneg_right (Nat.cast_le.mpr many) (by positivity))
  simp only [Word,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,pow_add,Nat.cast_mul]
  have pos : 0 < (Fintype.card A:ℝ) := by positivity
  exact le_of_eq (by field_simp)

/-- Equality of packet-word distributions suffices. The finite residual
probability space is the positive support of the joint law of (U,V). -/
structure Uniform (q : Pack A) (i : A) (s h : ℕ) where
  X : Type
  [space : MeasurableSpace X]
  [atoms : MeasurableSingletonClass X]
  [finite : Fintype X]
  [live : Nonempty X]
  μ : Measure X
  [prob : IsProbabilityMeasure μ]
  full : ∀ x, 0 < μ.real {x}
  u : X → List A
  v : X → List A
  law : ∀ T : Set (List A),
    (((uniformOn (univ : Set (Word A s))).prod μ).prod (coin (h+1))).real
        (timed i (fun z => List.ofFn z.1 ++ u z.2) (fun z => v z.2) ⁻¹' T) =
      q.ν.real (q.word ⁻¹' T)

attribute [instance] Uniform.space Uniform.atoms Uniform.finite Uniform.live Uniform.prob

def Uniform.draw (p : Uniform q i s h) : Dial q i h where
  X := Word A s × p.X
  μ := (uniformOn univ).prod p.μ
  full := by
    intro x
    rw [show ({x} : Set (Word A s × p.X)) = ({x.1} : Set (Word A s)) ×ˢ {x.2} by simp,
      measureReal_prod_prod,uniform_mass]
    apply mul_pos _ (p.full _)
    simp only [Set.toFinset_singleton,Finset.card_singleton]
    positivity
  front z := List.ofFn z.1 ++ p.u z.2
  back z := p.v z.2
  law := p.law

theorem Uniform.prefixes (p : Uniform q i s h) (u : List A) (long : u.length ≤ s) :
    ((Fintype.card A:ℝ)^u.length)⁻¹ ≤ p.draw.μ.real {x | starts u (p.draw.front x)} := by
  let T := {x : Word A s | starts u (List.ofFn x)}
  have bound := prefix_mass u long
  have e : ((uniformOn univ).prod p.μ).real (T ×ˢ univ) = (uniformOn univ).real T := by
    rw [measureReal_prod_prod,probReal_univ,mul_one]
  refine bound.trans (e.ge.trans (measureReal_mono ?_))
  rintro ⟨x,y⟩ ⟨⟨w,ew⟩,_⟩
  refine ⟨w ++ p.u y,?_⟩
  change List.ofFn x ++ p.u y = _
  rw [ew,List.append_assoc]

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! Keeping both neighbors of the first clock in range, uniformly in the horizon. Only a fixed marker prefix is prescribed. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {q : Pack A} {b : A} {s h N : ℕ}

def interval (J h : ℕ) := {t : Fin (h+1) | J ≤ t.val ∧ t.val ≤ h/2}

theorem room_mass {J : ℕ} (long : 4*J ≤ h) :
    (1/4:ℝ) ≤ (coin (h+1)).real (interval J h) := by
  let T : Finset (Fin (h+1)) := (interval J h).toFinset
  let e : Fin (h/4+1) ↪ Fin (h+1) :=
    { toFun := fun a => ⟨J+a.val,by omega⟩
      inj' := by
        intro x y eq
        exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)) }
  have sub : Finset.univ.map e ⊆ T := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    apply Set.mem_toFinset.mpr
    change J ≤ J+a.val ∧ J+a.val ≤ h/2
    omega
  have many : h/4+1 ≤ T.card := by simpa using Finset.card_le_card sub
  rw [coin,uniform_mass,Fintype.card_fin]
  apply (le_div_iff₀ (by positivity)).mpr
  have cap : ((h+1:ℕ):ℝ) ≤ 4*T.card := by exact_mod_cast (show h+1 ≤ 4*T.card by omega)
  change _ ≤ (T.card:ℝ)
  linarith only [cap]

namespace Dial

variable (p : Dial q i h)

def markSet (U : List A) := {x | ∃ W, p.front x = U ++ W}

def ready (m : ℕ) (U : List A) (J : ℕ) : Set (Word p.Wheel m) :=
  Set.pi univ (fun _ => p.markSet U ×ˢ interval J h)

theorem ready_mass (m : ℕ) {U : List A} {J : ℕ} {δ : ℝ} (cost : 0 ≤ δ)
    (mark : δ ≤ p.μ.real (p.markSet U)) (long : 4*J ≤ h) :
    (δ/4)^m ≤ (p.joint m).real (p.ready m U J) := by
  rw [joint,ready,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply pow_le_pow_left₀ (by positivity)
  change δ/4 ≤ p.law₁.real _
  rw [law₁,measureReal_prod_prod,div_eq_mul_one_div]
  exact mul_le_mul mark (room_mass long) (by norm_num) measureReal_nonneg

theorem ready_at {U : List A} {J : ℕ} {w : Word p.Wheel m}
    (hw : w ∈ p.ready m U J) (a : Fin m) :
    (∃ W, p.front (w a).1 = U ++ W) ∧ J ≤ (w a).2.val ∧ (w a).2.val ≤ h/2 :=
  hw a (mem_univ _)

end Dial

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! Clock coupling for row events that factor through their spelled words. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {q : Pack A} {b : A} {s h N : ℕ}

namespace Dial
variable (p : Dial q i h)

open Draw (shifts)

def turn (t : Fin (h+1)) (a : Bool) (w : Word p.Wheel (m+1)) : Word q.R (m+1) :=
  p.spin (shifts m t a) w

def success (T : Set (Word q.R (m+1))) (w : Word p.Wheel (m+1)) : Set (Fin (h+1)) :=
  {t | p.turn t false w ∈ T ∨ p.turn t true w ∈ T}

theorem pair_count (T : Set (Word q.R (m+1))) (w : Word p.Wheel (m+1)) :
    (Finset.univ.filter (fun t => t ∈ p.success T w)).card ≤
      (Finset.univ.filter (fun a : Fin (h+1) × Bool => p.turn a.1 a.2 w ∈ T)).card := by
  let S := Finset.univ.filter (fun a : Fin (h+1) × Bool => p.turn a.1 a.2 w ∈ T)
  refine (Finset.card_le_card (t := S.image Prod.fst) ?_).trans Finset.card_image_le
  intro t ht
  rcases (show p.turn t false w ∈ T ∨ p.turn t true w ∈ T from
      (Finset.mem_filter.mp ht).2) with a|a
  · exact Finset.mem_image.mpr ⟨(t,false),Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩,rfl⟩
  exact Finset.mem_image.mpr ⟨(t,true),Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩,rfl⟩

theorem pay {U : List A} {J : ℕ} {δ : ℝ} (cost : 0 ≤ δ)
    (mark : δ ≤ p.μ.real (p.markSet U)) (long : 4*J ≤ h)
    (T : Set (Word q.R (m+1)))
    (stable : ∀ u v, q.row u = q.row v → (u ∈ T ↔ v ∈ T)) {c : ℝ} (pc : 0 ≤ c)
    (hit : ∀ w ∈ p.ready (m+1) U J, c*(h+1) ≤
      (Finset.univ.filter fun t => t ∈ p.success T w).card) :
    (δ/4)^(m+1) * c / 2 ≤ (Scan.law q (m+1)).real T := by
  let f := fun (a : Fin (h+1) × Bool) => p.turn (m:=m) a.1 a.2
  have r := Clock.counting (p.joint (m+1)) (normalizedLaw q (m+1)) (p.ready (m+1) U J) T f
    (fun a => p.spin_preserving _) (c := c*(h+1))
    (fun w hw => (hit w hw).trans (Nat.cast_le.mpr (p.pair_count T w)))
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat] at r
  have a := mul_le_mul_of_nonneg_right (p.ready_mass (m+1) cost mark long)
    (show 0 ≤ c*(h+1) by positivity)
  rw [←row_law q _ T stable]
  apply le_of_mul_le_mul_right _ (show 0 < (h:ℝ)+1 by positivity)
  linarith only [a,r]

end Dial

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! Expose the first variable run after the entire front, preserving the coupled suffix. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {q : Pack A} {b : A} {s h N : ℕ}

namespace Dial
variable (p : Dial q i h)

open Draw (shifts)

open Shield (toll)
open Frame (depth)
variable {U₀ : List A} {J₀ : ℕ} {u t : Fin (h+1)}
    {w : Word p.Wheel (m+1)}

def suffix (w : Word p.Wheel (m+1)) (t : Fin (h+1)) :=
  p.back (w 0).1 ++ q.row (fun j : Fin m => p.read (p.roll t (w j.succ)))

def power (w : Word p.Wheel (m+1)) (t : Fin (h+1)) := (w 0).2.val+t.val

def head (P : List A) (w : Word p.Wheel (m+1)) := P ++ p.front (w 0).1

def level (φ : A → ℂ → ℂ) (r : ℂ) (P : List A) (w : Word p.Wheel (m+1)) (t : Fin (h+1)) :=
  depth φ (p.head P w) (p.suffix w t) r (p.power w t)

theorem exposed (P : List A) (hw : w ∈ p.ready (m+1) U₀ J₀)
    (early : t.val ≤ h/2) (a : Bool) (room : a = true → t.val < h/2) :
    P ++ q.row (p.turn t a w) =
      clock (p.head P w) i (p.power w t + (if a then 1 else 0)) (p.suffix w t) := by
  have small := (p.ready_at hw 0).2.2
  have eq : ((w 0).2 + (if a then t+1 else t)).val =
      (w 0).2.val + t.val + (if a then 1 else 0) := by
    cases a
    · simp only [Bool.false_eq_true,if_false,Nat.add_zero]
      rw [Fin.val_add,Nat.mod_eq_of_lt (by omega)]
    · have high := room rfl
      have one : (1:Fin (h+1)).val = 1 := by
        change 1 % (h+1) = 1
        exact Nat.mod_eq_of_lt (by omega)
      simp only [if_true,←add_assoc,Fin.val_add,one]
      rw [Nat.mod_eq_of_lt (show (w 0).2.val+t.val < h+1 by omega),
        Nat.mod_eq_of_lt (by omega)]
  have top : q.word (p.turn t a w 0) =
      (p.front (w 0).1 ++ List.replicate (p.power w t + if a then 1 else 0) i) ++
      p.back (w 0).1 := by
    simp only [turn,spin,p.word,roll,shifts,Fin.cases_zero,eq,power]
  have next (k : Fin m) : p.turn t a w k.succ = p.read (p.roll t (w k.succ)) := by
    simp only [turn,spin,shifts,Fin.cases_succ]
  simp only [Pack.row,List.ofFn_succ,List.flatten_cons,top,next,clock,head,suffix,List.append_assoc]

theorem straight (P : List A) (hw : w ∈ p.ready (m+1) U₀ J₀)
    (early : t.val ≤ h/2) :
    P ++ q.row (p.turn t false w) = clock (p.head P w) i (p.power w t) (p.suffix w t) := by
  simpa using p.exposed P hw early false (by simp)

theorem next (P : List A) (hw : w ∈ p.ready (m+1) U₀ J₀) (early : t.val < h/2) :
    P ++ q.row (p.turn t true w) =
      clock (p.head P w) i (p.power w t+1) (p.suffix w t) :=
  p.exposed P hw early.le true (fun _ => early)

end Dial

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! Logarithmic contraction on a rotated row of uniformly timed packets. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {q : Pack A} {b : A} {s h N : ℕ}

namespace Dial
variable (p : Dial q i h)

open Draw (shifts)

open Shield (toll)
open Frame (depth)
variable {U₀ : List A} {J₀ : ℕ} {u t : Fin (h+1)}
    {w : Word p.Wheel (m+1)}

open Draw (tariff error)
variable [Fintype A] (g : Ground F K D I V i r)
include g

theorem reading (x : p.Wheel) (small : x.2.val ≤ h/2) (early : t.val ≤ h/2) :
    |Frame.charge φ (q.word (p.read (p.roll t x))) -
      (Frame.charge φ (q.word (p.read x)) + t.val*bits ‖r‖)| ≤ 2*toll g.data := by
  let O := p.front x.1
  let U := p.back x.1
  let k := x.2.val
  have eq : q.word (p.read x) = clock O i k U := by
    rw [p.word,clock,List.append_assoc]
  have new : q.word (p.read (p.roll t x)) = clock O i (k+t.val) U := by
    have a : (x.2+t).val = x.2.val+t.val := by
      rw [Fin.val_add,Nat.mod_eq_of_lt (by omega)]
    simp only [p.word,roll,clock,O,U,k,a,List.append_assoc]
  rw [eq,new]
  have a := abs_le.mp (Frame.clock_charge g O U k)
  have d := abs_le.mp (Frame.clock_charge g O U (k+t.val))
  rw [Frame.depth_eq g] at a d
  rw [Nat.cast_add] at d
  exact abs_le.mpr ⟨by linarith only [a.2,d.1],by linarith only [a.1,d.2]⟩

def initial (φ : A → ℂ → ℂ) (P : List A) (w : Word p.Wheel (m+1)) :=
  Frame.charge φ P + ∑ j, Frame.charge φ (q.word (p.read (w j)))

def expected (φ : A → ℂ → ℂ) (r : ℂ) (P : List A) (w : Word p.Wheel (m+1)) (t : Fin (h+1)) :=
  p.initial φ P w + ((m:ℝ)+1)*bits ‖r‖*t.val

theorem accurate (P : List A) (hw : w ∈ p.ready (m+1) U₀ J₀) (early : t.val ≤ h/2) :
    |p.level φ r P w t - p.expected φ r P w t| ≤ error g m := by
  let v := p.turn t false w
  have e (k : Fin (m+1)) : v k = p.read (p.roll t (w k)) := by
    cases k using Fin.cases <;> simp [v,turn,spin,shifts]
  have a (k : Fin (m+1)) :
      |Frame.charge φ (q.word (v k)) - (Frame.charge φ (q.word (p.read (w k))) +
        t.val*bits ‖r‖)| ≤ 2*toll g.data := by
    rw [e]
    exact p.reading g (w k) (p.ready_at hw k).2.2 early
  have d := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    (s := Finset.univ) (fun k _ => a k))
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_succ] at d
  have c := tariff g v
  rw [Nat.cast_succ] at c
  have b := Frame.appended g P (q.row v)
  have f := Frame.clock_charge g (p.head P w) (p.suffix w t) (p.power w t)
  rw [←p.straight P hw early] at f
  unfold level expected initial error
  dsimp [v] at d c b
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp d).1,(abs_le.mp c).1,(abs_le.mp b).1,
    (abs_le.mp f).2],by linarith only [(abs_le.mp d).2,(abs_le.mp c).2,(abs_le.mp b).2,
      (abs_le.mp f).1]⟩

end Dial

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! Reach, headroom and increment bounds for uniformly timed packets. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {q : Pack A} {b : A} {s h N : ℕ}

namespace Dial
variable (p : Dial q i h)

open Draw (shifts)

open Shield (toll)
open Frame (depth)
variable {U₀ : List A} {J₀ : ℕ} {u t : Fin (h+1)}
    {w : Word p.Wheel (m+1)}

open Draw (error tick tolls lead)
variable [Fintype A] (g : Ground F K D I V i r)
variable {R J c H v L : ℕ} {η : ℝ}
open Clock (half)
include g

theorem one_tick (P : List A) (hw : w ∈ p.ready (m+1) U₀ J₀)
    (u t : Fin (h+1)) (ht : t.val ≤ h/2) (eq : t.val = u.val+1) :
    p.level φ r P w t ≤ p.level φ r P w u + tick g m := by
  have x := (abs_le.mp (p.accurate g P hw ht)).2
  have y := (abs_le.mp (p.accurate g P hw (show u.val ≤ h/2 by omega))).1
  have a : ((m:ℝ)+1)*bits ‖r‖ + 2*error g m ≤ tick g m := Nat.le_ceil _
  unfold expected at x y
  rw [eq,Nat.cast_add,Nat.cast_one] at x
  linarith only [x,y,a]

theorem reaches (P : List A) (hw : w ∈ p.ready (m+1) U₀ J₀)
    (enough : 2*((R:ℝ)+1)*L ≤ ((m:ℝ)+1)*bits ‖r‖)
    (live : n ≤ L*h) (small : tolls g m ≤ n) :
    p.level φ r P w 0 + R*n + 1 ≤ p.level φ r P w (half h) := by
  have x := (abs_le.mp (p.accurate g P hw (show (0 : Fin (h+1)).val ≤ h/2 by simp))).2
  have y := (abs_le.mp (p.accurate g P hw (show (half h).val ≤ h/2 from le_rfl))).1
  have lo : (h:ℝ) ≤ 2*((half h).val:ℝ)+1 :=
    by exact_mod_cast (show h ≤ 2*(half h).val+1 by unfold half; simp only; omega)
  have h₁ := mul_le_mul_of_nonneg_left lo
    (mul_nonneg (show 0 ≤ (m:ℝ)+1 by positivity) (Frame.rate_pos g).le)
  have h₂ := mul_le_mul_of_nonneg_right enough (Nat.cast_nonneg (α:=ℝ) h)
  have l : (n:ℝ) ≤ L*(h:ℝ) := by exact_mod_cast live
  have h₃ := mul_le_mul_of_nonneg_left l (show 0 ≤ (R:ℝ)+1 by positivity)
  have e : 0 ≤ error g m := mul_nonneg (by positivity) (Shield.toll_nonneg g.data)
  unfold expected at x y
  simp only [Fin.val_zero,Nat.cast_zero,mul_zero,add_zero] at x
  unfold tolls at small
  have rate := mul_nonneg (show 0 ≤ (m:ℝ)+1 by positivity) (Frame.rate_pos g).le
  linarith only [h₁,h₂,h₃,x,y,small,e,rate]

theorem room (P : List A) (hw : w ∈ p.ready (m+1) U₀ J₀) (hn : 1 ≤ n)
    (short : ∀ a, (q.word a).length ≤ N*n) (small : error g m ≤ n)
    (high : Frame.charge φ P + lead g N m R c J*n ≤ v) :
    p.level φ r P w 0 + R*n + c + J + 1 ≤ v := by
  have x := (abs_le.mp (p.accurate g P hw (show (0 : Fin (h+1)).val ≤ h/2 by simp))).2
  have each (a) : Frame.charge φ (q.word a) ≤ g.P*(N:ℝ)*n := by
    have k : ((q.word a).length:ℝ) ≤ N*(n:ℝ) := by exact_mod_cast short a
    rw [mul_assoc]
    exact (expense g (q.word a) g.center).2.trans
      (mul_le_mul_of_nonneg_left k (Nat.cast_nonneg _))
  have h := Finset.sum_le_sum (s := Finset.univ) fun j => fun _ => each (p.read (w j))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at h
  have sn : (1:ℝ) ≤ n := by exact_mod_cast hn
  have a := mul_le_mul_of_nonneg_left sn (show 0 ≤ (c:ℝ)+J+1 by positivity)
  unfold expected initial at x
  simp only [Fin.val_zero,Nat.cast_zero,mul_zero,add_zero] at x
  unfold lead at high
  push_cast at high
  linarith only [x,h,small,a,high]

end Dial

end Sampled
end CutOverlaps.History.Sets.Scan
end
