import CutOverlaps.JunctionPosterior
import CutOverlaps.JunctionVisits

/-! Differentiate each symbol submeasure with respect to the point
law, in the row conditioned on the past and the available factor. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {μ : Measure Ω} {U : Ω → X} {V : Ω → Y}

namespace Conditional

variable (K : Conditional μ U) {f g : Ω → ℝ≥0∞}

variable {I : Type*} [Countable I] (R : Report Ω I)

variable [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    {F : Ω → Z} (m : Measurable F)

variable {J : Type*} [Countable J] {r : J → ℝ} {B : ℝ}

variable [HasBesicovitchCovering Z] [IsProbabilityMeasure μ] (L : Conditional μ V)

include m in
theorem differentiated
    (refines : ∀ x y, V x = V y → U x = U y ∧ F x = F y)
    (q : Ω → I → Z → ℝ≥0∞) (mq : ∀ x i, Measurable (q x i))
    (value : ∀ x y, U y = U x → ∀ i, L.row y (R.fibre i) = q x i (F y)) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂K.row x, Tendsto (K.fraction R F y) (𝓝[>] 0)
      (𝓝 (L.probability R y)) := by
  have d := ae_all_iff.mpr fun i => K.density L m (R.fibre_m i) refines
    (fun x => q x i) (fun x => mq x i) (fun x y h => value x y h i)
  filter_upwards [d,K.fibre] with x hx here
  let ν := (K.row x).map F
  let ξ := fun i => ((K.row x).restrict (R.fibre i)).map F
  have e (i : I) : (ξ i).rnDeriv ν =ᵐ[ν] q x i := by
    unfold ξ ν
    rw [hx i]
    exact Measure.rnDeriv_withDensity _ (mq x i)
  have l (i : I) := ae_of_ae_map m.aemeasurable
    ((Besicovitch.ae_tendsto_rnDeriv (ξ i) ν).and (e i))
  filter_upwards [here,ae_all_iff.mpr l] with y hy ly
  obtain ⟨t,z⟩ := ly (R y)
  rw [z,←value x y hy] at t
  refine (show Tendsto _ _ _ from t).congr' ?_
  refine Eventually.of_forall fun a => ?_
  rw [fraction,K.part_eq R m,K.whole_eq m,K.fixed hy]

include m in
theorem error_limit {l : Filter J} [l.IsCountablyGenerated]
    (hr : Tendsto r l (𝓝[>] 0))
    (refines : ∀ x y, V x = V y → U x = U y ∧ F x = F y)
    (q : Ω → I → Z → ℝ≥0∞) (mq : ∀ x i, Measurable (q x i))
    (value : ∀ x y, U y = U x → ∀ i, L.row y (R.fibre i) = q x i (F y)) :
    ∀ᵐ x ∂μ, Tendsto (fun j => K.localInfo R F x (r j) - L.surprise R x) l (𝓝 0) := by
  apply K.recover (measurableSet_tendsto _ (fun j =>
    (K.localInfo_m R m (r j)).sub (L.surprise_m R)))
  filter_upwards [K.differentiated R m L refines q mq value,K.row_ae (L.positive R)]
    with x hx px
  filter_upwards [hx,px] with y hy py
  have fin : L.probability R y ≠ ∞ := measure_ne_top _ _
  have t := ((((ENNReal.tendsto_toReal fin).comp (hy.comp hr)).log py.ne').neg).div_const
    (Real.log 2)
  have a : Tendsto (fun j => K.localInfo R F y (r j)) l (𝓝 (L.surprise R y)) := t
  simpa only [sub_self] using a.sub_const (L.surprise R y)

end Conditional

end CutOverlaps.History.Junction
end

/-! Times of first and last visits. All maps are total, with the
value on a missing visit immaterial for the induced probability. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Visit

theorem start (P : ℕ → Prop) : ∃ k, P k ∨ ∀ j, ¬P j := by
  by_cases h : ∃ k, P k
  · exact ⟨_,Or.inl h.choose_spec⟩
  exact ⟨0,Or.inr (not_exists.mp h)⟩

def seek (P : ℕ → Prop) : ℕ := Nat.find (start P)

theorem seek_hit {P : ℕ → Prop} (h : ∃ j, P j) : P (seek P) :=
  (Nat.find_spec (start P)).resolve_right (not_forall.mpr ⟨h.choose,not_not.mpr h.choose_spec⟩)

theorem seek_le {P : ℕ → Prop} {k : ℕ} (h : P k) : seek P ≤ k :=
  Nat.find_min' (start P) (.inl h)

theorem seek_eq {P : ℕ → Prop} {k : ℕ} (h : P k) (before : ∀ i < k, ¬ P i) :
    seek P = k := le_antisymm (seek_le h)
      (le_of_not_gt fun lt => before _ lt (seek_hit ⟨k,h⟩))

theorem seek_m {P : Path A → ℕ → Prop} (m : ∀ k, MeasurableSet {x | P x k}) :
    Measurable (fun x => seek (P x)) := by
  apply measurable_find
  intro k
  rw [setOf_or,setOf_forall]
  exact (m k).union (MeasurableSet.iInter fun j => (m j).compl)

variable {S : Set (Path A)} {x : Path A} {k : ℕ}

def wait (S : Set (Path A)) (x : Path A) := seek (fun k => shift k x ∈ S)
def age (S : Set (Path A)) (x : Path A) := seek (fun k : ℕ => shift (-(k:ℤ)) x ∈ S)
def gap (S : Set (Path A)) (x : Path A) := wait S (shift 1 x) + 1
def delay (S : Set (Path A)) (x : Path A) := age S (shift (-1) x) + 1
def entry (S : Set (Path A)) (x : Path A) := shift (wait S x) x
def next (S : Set (Path A)) (x : Path A) := entry S (shift 1 x)
def prev (S : Set (Path A)) (x : Path A) := shift (-(delay S x:ℤ)) x

theorem wait_m (m : MeasurableSet S) : Measurable (wait S) :=
  seek_m fun _ => measurable_shift _ m

theorem age_m (m : MeasurableSet S) : Measurable (age S) :=
  seek_m fun _ => measurable_shift _ m

theorem gap_m (m : MeasurableSet S) : Measurable (gap S) :=
  ((wait_m m).comp (measurable_shift _)).add_const (1:ℕ)

theorem delay_m (m : MeasurableSet S) : Measurable (delay S) :=
  ((age_m m).comp (measurable_shift _)).add_const (1:ℕ)

theorem entry_m (m : MeasurableSet S) : Measurable (entry S) := by
  have h : Measurable (fun v : ℕ × Path A => shift v.1 v.2) :=
    measurable_from_prod_countable_right (fun i => measurable_shift (A := A) (i:ℤ))
  exact h.comp ((wait_m m).prodMk measurable_id)

theorem next_m (m : MeasurableSet S) : Measurable (next S) :=
  (entry_m m).comp (measurable_shift _)

theorem prev_m (m : MeasurableSet S) : Measurable (prev S) := by
  have h : Measurable (fun v : ℕ × Path A => shift (-(v.1:ℤ)) v.2) :=
    measurable_from_prod_countable_right (fun i => measurable_shift (A := A) (-(i:ℤ)))
  exact h.comp ((delay_m m).prodMk measurable_id)

omit [MeasurableSpace A] in
theorem entry_self (hx : x ∈ S) : entry S x = x := by
  have zero : wait S x ≤ 0 := seek_le (by simpa)
  simp [entry,Nat.eq_zero_of_le_zero zero]

omit [MeasurableSpace A] in
theorem next_eq (S : Set (Path A)) (x : Path A) : next S x = shift (gap S x) x := by
  unfold next entry gap
  rw [add_at,Nat.cast_add,Nat.cast_one,add_comm]

omit [MeasurableSpace A] in
theorem gap_pos (S : Set (Path A)) (x : Path A) : 0 < gap S x := Nat.succ_pos _

omit [MeasurableSpace A] in
theorem gap_le (h : shift k x ∈ S) (pos : 0 < k) : gap S x ≤ k := by
  cases k with
  | zero => omega
  | succ k =>
    apply Nat.succ_le_succ
    apply seek_le
    simpa only [add_at,add_comm,Nat.cast_succ] using h

omit [MeasurableSpace A] in
theorem gap_min (h : 0 < k) (lt : k < gap S x) : shift k x ∉ S :=
  fun hit => (not_le.mpr lt) (gap_le hit h)

omit [MeasurableSpace A] in
theorem gap_eq (pos : 0 < k) (hit : shift k x ∈ S)
    (small : ∀ i : ℕ, 0 < i → i < k → shift i x ∉ S) : gap S x = k := by
  apply le_antisymm (gap_le hit pos)
  cases k with
  | zero => omega
  | succ k =>
    have v : shift k (shift 1 x) ∈ S := by simpa only [add_at,add_comm,Nat.cast_succ] using hit
    have r : shift (wait S (shift 1 x)) (shift 1 x) ∈ S := seek_hit (P := fun j : ℕ => shift j (shift 1 x) ∈ S) ⟨k,v⟩
    exact le_of_not_gt fun lt => small _ (gap_pos S x) lt (by rw [←next_eq]; exact r)

omit [MeasurableSpace A] in
theorem entry_next (miss : x ∉ S) (exists_hit : ∃ i : ℕ, shift i x ∈ S) :
    entry S x = next S x := by
  have h : shift (wait S x) x ∈ S := seek_hit exists_hit
  have pos : 0 < wait S x := Nat.pos_of_ne_zero fun e => by
    rw [e] at h
    exact miss (by simpa using h)
  rw [next_eq,gap_eq pos h (fun _ _ lt hit => (not_le.mpr lt) (seek_le hit))]
  rfl

theorem next_in (p : Law A) (m : MeasurableSet S) (live : p.μ S ≠ 0) :
    ∀ᵐ x ∂p.μ, next S x ∈ S := by
  filter_upwards [(p.moves 1).quasiMeasurePreserving.ae (p.visit m live)] with x hx
  simp only [Nat.cast_one] at hx
  exact seek_hit hx

end Visit

end CutOverlaps.History.Junction
end

/-! First return preserves the probability conditioned on the base.
A probe composed with the first entrance agrees with its one-step shift
off the base. This proves preservation by cancellation and also transfers
invariant sets. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Visit

variable {S : Set (Path A)}

theorem preserve (p : Law A) (m : MeasurableSet S) (live : p.μ S ≠ 0) :
    MeasurePreserving (next S) (p.μ.restrict S) (p.μ.restrict S) := by
  refine ⟨next_m m,Measure.ext fun T mt => ?_⟩
  rw [Measure.map_apply (next_m m) mt,Measure.restrict_apply (next_m m mt),
    Measure.restrict_apply mt]
  have outer : p.μ (next S ⁻¹' T \ S) = p.μ (entry S ⁻¹' T \ S) := by
    apply measure_congr
    filter_upwards [p.visit m live] with x hit
    apply propext
    change (next S x ∈ T ∧ x ∉ S) ↔ (entry S x ∈ T ∧ x ∉ S)
    by_cases hx : x ∈ S
    · simp [hx]
    rw [entry_next hx hit]
  have inner : entry S ⁻¹' T ∩ S = T ∩ S := by
    ext x
    by_cases hx : x ∈ S
    · simp [entry_self hx,hx]
    simp [hx]
  apply (ENNReal.add_left_inj (measure_ne_top p.μ (next S ⁻¹' T \ S))).mp
  rw [measure_inter_add_diff _ m,outer,←inner,measure_inter_add_diff _ m]
  exact p.erg.measure_preimage (entry_m m mt).nullMeasurableSet

theorem ergodic (hs : s ∈ p.active) :
    Ergodic (next (p.cell s)) (p.atState s) := by
  have ms := p.cell_m s
  refine ⟨(preserve p ms hs).smul_measure (p.μ (p.cell s))⁻¹,⟨?_⟩⟩
  intro T mt invariant
  let B := entry (p.cell s) ⁻¹' T
  have down : shift 1 ⁻¹' B ≤ᵐ[p.μ] B := by
    filter_upwards [p.visit ms hs] with x hv
    change next (p.cell s) x ∈ T → entry (p.cell s) x ∈ T
    by_cases hx : x ∈ p.cell s
    · rw [entry_self hx]
      change x ∈ next (p.cell s) ⁻¹' T → x ∈ T
      rw [invariant]
      exact id
    rw [entry_next hx hv]
    exact id
  have transfer : ∀ D : Set (Path A), (B =ᵐ[p.μ] D) → T =ᵐ[p.atState s] D := by
    intro D h
    apply (p.at_iff s).mpr
    filter_upwards [h] with x e
    intro hx
    change (entry (p.cell s) x ∈ T) = (x ∈ D) at e
    rw [entry_self (show x ∈ p.cell s from hx)] at e
    exact e
  exact eventuallyConst_set'.mpr ((p.erg.ae_empty_or_univ_of_preimage_ae_le
    (entry_m ms mt).nullMeasurableSet down).imp (transfer _) (transfer _))

theorem ergodic_image {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {T : X → X} {U : Y → Y} {g : X → Y}
    (erg : Ergodic T μ) (mu : Measurable U) (mg : Measurable g)
    (commutes : ∀ᵐ x ∂μ, U (g x) = g (T x)) : Ergodic U (μ.map g) := by
  refine ⟨⟨mu,?_⟩,⟨?_⟩⟩
  · rw [Measure.map_map mu mg,Measure.map_congr (show U ∘ g =ᵐ[μ] g ∘ T from commutes),
      ←Measure.map_map mg erg.measurable,erg.map_eq]
  intro S ms eq
  have down : T ⁻¹' (g ⁻¹' S) ≤ᵐ[μ] g ⁻¹' S := by
    filter_upwards [commutes] with x hx
    change g (T x) ∈ S → g x ∈ S
    rw [←hx]
    change g x ∈ U ⁻¹' S → g x ∈ S
    rw [eq]
    exact id
  rw [eventuallyConst_set',ae_eq_empty,ae_eq_univ,
    Measure.map_apply mg ms,Measure.map_apply mg ms.compl]
  simpa only [ae_eq_empty,ae_eq_univ,preimage_compl] using
    erg.ae_empty_or_univ_of_preimage_ae_le (mg ms).nullMeasurableSet down

end Visit

end CutOverlaps.History.Junction
end

/-! Tower levels via the last visit. An equality of nonnegative
integrals avoids any integrability or entropy assumption on the labels. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Visit

variable {S : Set (Path A)} {x : Path A} {k : ℕ}

omit [MeasurableSpace A] in
theorem age_of_gap (hx : x ∈ S) (lt : k < gap S x) : age S (shift k x) = k := by
  apply seek_eq
  · rwa [back]
  intro i hi
  rw [add_at,show (k:ℤ) + -↑i = ((k-i:ℕ) : ℤ) by omega]
  exact gap_min (by omega) (by omega)

omit [MeasurableSpace A] in
theorem prev_next (hx : x ∈ S) :
    delay S (next S x) = gap S x ∧ prev S (next S x) = x := by
  have e : delay S (next S x) = gap S x := by
    unfold delay
    rw [next_eq,add_at,show (gap S x : ℤ) + -1 = ((gap S x-1 : ℕ) : ℤ) by
      have := gap_pos S x; omega,age_of_gap hx (by have := gap_pos S x; omega)]
    have := gap_pos S x
    omega
  exact ⟨e,by unfold prev; rw [e,next_eq,back]⟩

omit [MeasurableSpace A] in
theorem gap_of_age (a : ∃ i : ℕ, shift (-(i:ℤ)) (shift k x) ∈ S)
    (b : next S x ∈ S) (h : age S (shift k x) = k) : x ∈ S ∧ k < gap S x := by
  have v : shift (-(age S (shift k x) : ℤ)) (shift k x) ∈ S := seek_hit a
  rw [h,back] at v
  refine ⟨v,lt_of_not_ge fun e => ?_⟩
  have l : age S (shift k x) ≤ k - gap S x := by
    apply seek_le
    rw [add_at,show (k:ℤ) + -↑(k-gap S x) = ↑(gap S x) by omega,←next_eq]
    exact b
  have := gap_pos S x
  omega

theorem level (p : Law A) (m : MeasurableSet S) (live : p.μ S ≠ 0) (k : ℕ) :
    ∀ᵐ x ∂p.μ, age S (shift k x) = k ↔ x ∈ S ∧ k < gap S x := by
  filter_upwards [(p.moves k).quasiMeasurePreserving.ae (p.visited m live),
    next_in p m live] with x a b
  exact ⟨gap_of_age a b,fun ⟨hx,lt⟩ => age_of_gap hx lt⟩

open scoped ENNReal

def cycle (S : Set (Path A)) (f : Path A → ℝ≥0∞) (x : Path A) :=
  ∑ i ∈ Finset.range (gap S x), f (shift i x)

theorem level_mass (p : Law A) (m : MeasurableSet S) (live : p.μ S ≠ 0)
    {f : Path A → ℝ≥0∞} (mf : Measurable f) (k : ℕ) :
    (∫⁻ x in S, (if k < gap S x then f (shift k x) else 0) ∂p.μ) =
      ∫⁻ x, (if k = age S x then f x else 0) ∂p.μ := by
  have mg : Measurable (fun x => if k = age S x then f x else 0) :=
    Measurable.ite (measurableSet_eq_fun measurable_const (age_m m)) mf measurable_const
  rw [←lintegral_indicator m,←(p.moves k).lintegral_comp mg]
  apply lintegral_congr_ae
  filter_upwards [level p m live k] with x eq
  simp only [Set.indicator,eq_comm (a := k),eq]
  by_cases h : x ∈ S <;> simp [h]

theorem kac (p : Law A) (m : MeasurableSet S) (live : p.μ S ≠ 0)
    {f : Path A → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ x in S, cycle S f x ∂p.μ) = ∫⁻ x, f x ∂p.μ := by
  let g := fun (k : ℕ) (x : Path A) => if k < gap S x then f (shift k x) else 0
  let h := fun (k : ℕ) (x : Path A) => if k = age S x then f x else 0
  have mg : ∀ k, Measurable (g k) := fun k =>
    Measurable.ite (measurableSet_lt measurable_const (gap_m m))
      (mf.comp (measurable_shift k)) measurable_const
  have mh : ∀ k, Measurable (h k) := fun k =>
    Measurable.ite (measurableSet_eq_fun measurable_const (age_m m)) mf measurable_const
  have sum (x : Path A) : cycle S f x = ∑' k, g k x := by
    rw [tsum_eq_sum (s := Finset.range (gap S x)) (fun k hk =>
      if_neg (mt Finset.mem_range.mpr hk))]
    exact Finset.sum_congr rfl (fun _ hi => (if_pos (Finset.mem_range.mp hi)).symm)
  calc
    _ = ∫⁻ x in S, ∑' k, g k x ∂p.μ := lintegral_congr sum
    _ = ∑' k, ∫⁻ x in S, g k x ∂p.μ := lintegral_tsum (fun k => (mg k).aemeasurable)
    _ = ∑' k, ∫⁻ x, h k x ∂p.μ := tsum_congr (level_mass p m live mf)
    _ = ∫⁻ x, ∑' k, h k x ∂p.μ := (lintegral_tsum (fun k => (mh k).aemeasurable)).symm
    _ = _ := lintegral_congr fun x => by exact tsum_ite_eq (age S x) (fun _ => f x)

theorem kac_cond (hs : s ∈ p.active) {f : Path A → ℝ≥0∞} (mf : Measurable f) :
    (∫⁻ x, cycle (p.cell s) f x ∂p.atState s) =
      (p.μ (p.cell s))⁻¹ * ∫⁻ x, f x ∂p.μ := by
  rw [Law.atState,ProbabilityTheory.cond,lintegral_smul_measure,kac p (p.cell_m s) hs mf]
  rfl

theorem kac_length (hs : s ∈ p.active) :
    (∫⁻ x, (gap (p.cell s) x : ℝ≥0∞) ∂p.atState s) = (p.μ (p.cell s))⁻¹ := by
  simpa [cycle] using kac_cond hs (measurable_const (a := (1 : ℝ≥0∞)))

end Visit

end CutOverlaps.History.Junction
end

/-! The induced alphabet consists exactly of words with positive first
return probability. Values on exceptional inputs are filled using one
of these words, never by adding a dummy letter. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Visit

structure Trip (p : Law A) (s : ℕ) where
  word : List A
  occurs : p.first (p.cell s) word

namespace Trip

instance : MeasurableSpace (Trip p s) := ⊤
instance : MeasurableSingletonClass (Trip p s) := ⟨fun _ => trivial⟩

theorem ext {i j : Trip p s} (h : i.word = j.word) : i = j := by
  cases i
  cases j
  congr

instance [Countable A] : Countable (Trip p s) :=
  Function.Injective.countable (show Function.Injective (word (p := p) (s := s)) from
    fun _ _ => ext)

def out (p : Law A) (s : ℕ) (x : Path A) := chunk (gap (p.cell s) x) x
def into (p : Law A) (s : ℕ) (x : Path A) := chunk (delay (p.cell s) x) (prev (p.cell s) x)

theorem out_excursion (hs : s ∈ p.active) :
    ∀ᵐ x ∂p.atState s, x ∈ Law.excursion (p.cell s) (out p s x) := by
  apply (p.at_iff s).mpr
  filter_upwards [next_in p (p.cell_m s) hs] with x hx
  intro here
  simp only [Law.excursion,mem_setOf_eq,out,length_chunk,←next_eq]
  exact ⟨here,hx,trivial,fun _ => gap_min⟩

variable [Countable A]

theorem out_occurs (hs : s ∈ p.active) :
    ∀ᵐ x ∂p.atState s, p.first (p.cell s) (out p s x) := by
  apply (p.at_iff s).mpr
  have ok := ae_all_iff.mpr fun w => p.occurs (Law.excursion (p.cell s) w)
  filter_upwards [ok,(p.at_iff s).mp (out_excursion hs)] with x hx here
  intro e
  exact ⟨by rw [out,length_chunk]; exact gap_pos _ _,hx _ (here e)⟩

theorem exists_trip (hs : s ∈ p.active) : Nonempty (Trip p s) := by
  haveI := p.at_prob hs
  obtain ⟨x,hx⟩ := (out_occurs hs).exists
  exact ⟨⟨out p s x,hx⟩⟩

def label (hs : s ∈ p.active) (w : List A) : Trip p s :=
  if h : p.first (p.cell s) w then ⟨w,h⟩ else Classical.choice (exists_trip hs)

theorem label_word (hs : s ∈ p.active) {w : List A} (h : p.first (p.cell s) w) :
    (label hs w).word = w := by simp [label,h]

def forward (hs : s ∈ p.active) (x : Path A) := label hs (out p s x)
def backward (hs : s ∈ p.active) (x : Path A) := label hs (into p s x)

theorem forward_word (hs : s ∈ p.active) :
    ∀ᵐ x ∂p.atState s, (forward hs x).word = out p s x :=
  (out_occurs hs).mono fun _ h => label_word hs h

theorem backward_next (hs : s ∈ p.active) (x : Path A) (hx : x ∈ p.cell s) :
    backward hs (next (p.cell s) x) = forward hs x := by
  unfold backward forward into out
  rw [(prev_next hx).1,(prev_next hx).2]

variable [MeasurableSingletonClass A]

theorem read_m (hs : s ∈ p.active) {g : Path A → ℕ} (mg : Measurable g)
    {h : Path A → Path A} (mh : Measurable h) :
    Measurable (fun x => label hs (chunk (g x) (h x))) := by
  have m : Measurable (fun z : ℕ × Path A => label hs (chunk z.1 z.2)) := by
    apply measurable_from_prod_countable_right
    intro n U _
    exact chunk_m n (fun w => label hs w ∈ U)
  exact m.comp (mg.prodMk mh)

theorem forward_m (hs : s ∈ p.active) : Measurable (forward hs) :=
  read_m hs (gap_m (p.cell_m s)) measurable_id

theorem backward_m (hs : s ∈ p.active) : Measurable (backward hs) :=
  read_m hs (delay_m (p.cell_m s)) (prev_m (p.cell_m s))

omit [MeasurableSingletonClass A] in
theorem positive (hs : s ∈ p.active) (a : Trip p s) :
    p.atState s {x | forward hs x = a} ≠ 0 := by
  have sub : Law.excursion (p.cell s) a.word ⊆ p.cell s ∩ {x | forward hs x = a} := by
    intro x hx
    have eq := gap_eq a.occurs.1 hx.2.1 hx.2.2.2
    refine ⟨hx.1,ext ?_⟩
    unfold forward out
    rw [eq,hx.2.2.1,label_word hs a.occurs]
  rw [Law.atState,ProbabilityTheory.cond_apply (p.cell_m s)]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
    (fun h => a.occurs.2 (measure_mono_null sub h))

end Trip

end CutOverlaps.History.Junction
end

/-! Shift-equivariant return blocks read in the two time directions. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Visit
namespace Trip
variable [Countable A]

def before (hs : s ∈ p.active) (x : Path A) : Stream (Trip p s) :=
  fun i => backward hs ((prev (p.cell s))^[i] x)

def after (hs : s ∈ p.active) (S : Set (Path A)) (x : Path A) : Stream (Trip p s) :=
  fun i => let y := (next S)^[i] x
           label hs (chunk (gap S y) y)

def blocks (hs : s ∈ p.active) (x : Path A) : Path (Trip p s) :=
  sew (before hs x,after hs (p.cell s) x)

theorem left (hs : s ∈ p.active) (x : Path A) : past (blocks hs x) = before hs x :=
  congrArg Prod.fst (cut_sew _)

theorem right (hs : s ∈ p.active) (x : Path A) : future (blocks hs x) = after hs (p.cell s) x :=
  congrArg Prod.snd (cut_sew _)

theorem pos_at (hs : s ∈ p.active) (x : Path A) (i : ℕ) :
    blocks hs x i = forward hs ((next (p.cell s))^[i] x) := by
  rw [←future_at (blocks hs x) i,right]
  rfl

theorem neg_at (hs : s ∈ p.active) (x : Path A) (i : ℕ) :
    blocks hs x (-↑i-1) = backward hs ((prev (p.cell s))^[i] x) :=
  congrFun (left hs x) i

theorem zeroth (hs : s ∈ p.active) (x : Path A) :
    blocks hs x 0 = forward hs x := by simpa using pos_at hs x 0

theorem commutes (hs : s ∈ p.active) (x : Path A) (hx : x ∈ p.cell s) :
    shift 1 (blocks hs x) = blocks hs (next (p.cell s) x) := by
  funext j
  change blocks hs x (j+1) = _
  by_cases hj : 0 ≤ j
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hj
    rw [←Nat.cast_succ,pos_at,pos_at,Function.iterate_succ_apply]
  by_cases h : j = -1
  · rw [h,neg_add_cancel,zeroth,backward_next hs x hx |>.symm]
    simpa using (neg_at hs (next (p.cell s) x) 0).symm
  let i := (-j-2).toNat
  have e : j = -↑(i+1:ℕ)-1 := by unfold i; omega
  rw [show j+1 = -↑i-1 by omega,neg_at,e,neg_at,Function.iterate_succ_apply,(prev_next hx).2]

variable [MeasurableSingletonClass A]

theorem before_m (hs : s ∈ p.active) : Measurable (before hs) :=
  measurable_pi_lambda _ fun i => (backward_m hs).comp ((prev_m (p.cell_m s)).iterate i)

theorem after_m (hs : s ∈ p.active) {S : Set (Path A)} (m : MeasurableSet S) :
    Measurable (after hs S) :=
  measurable_pi_lambda _ fun i => (read_m hs (gap_m m) measurable_id).comp ((next_m m).iterate i)

theorem blocks_m (hs : s ∈ p.active) : Measurable (blocks hs) :=
  sew_m.comp ((before_m hs).prodMk (after_m hs (p.cell_m s)))

def process (hs : s ∈ p.active) := (p.atState s).map (blocks hs)

instance prob (hs : s ∈ p.active) : IsProbabilityMeasure (process hs) := by
  haveI := p.at_prob hs
  exact Measure.isProbabilityMeasure_map (blocks_m hs).aemeasurable

theorem stationary (hs : s ∈ p.active) : Ergodic (shift 1) (process hs) := by
  haveI := p.at_prob hs
  exact ergodic_image (ergodic hs) (measurable_shift _) (blocks_m hs)
    ((p.at_iff s).mpr (Eventually.of_forall (commutes hs)))

theorem every_letter (hs : s ∈ p.active) (i : Trip p s) : process hs {u | u 0 = i} ≠ 0 := by
  rw [process,Measure.map_apply (blocks_m hs)
    (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)]
  have eq : blocks hs ⁻¹' {u | u 0 = i} = {x | forward hs x = i} := by
    ext x
    simp [zeroth]
  rw [eq]
  exact positive hs i

end Trip

end CutOverlaps.History.Junction
end

/-! A compatible family is uniquely determined by its value on a single
positive state. No path concatenation in the state graph is assumed. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : A → E ≃ᵃ[ℝ] E} {V W : ℕ → Submodule ℝ E}
    [MeasurableSpace E] {Y : Path A → E}

structure Compatible (p : Law A) (Y : Path A → E) (f : A → E ≃ᵃ[ℝ] E)
    (V : ℕ → Submodule ℝ E) : Prop where
  inside : ∀ t ∈ p.active, V t ≤ (p.room Y t).direction
  along : Along p (direction ∘ f) V
  outside : ∀ t ∉ p.active, V t = ⊥

abbrev Family (p : Law A) (Y : Path A → E) (f : A → E ≃ᵃ[ℝ] E) :=
  {V : ℕ → Submodule ℝ E // Compatible p Y f V}

abbrev Kernel (p : Law A) (Y : Path A → E) (f : A → E ≃ᵃ[ℝ] E) (s : ℕ) :=
  {T : Submodule ℝ E // T ≤ (p.room Y s).direction ∧
    ∀ w, p.first (p.cell s) w → planes f w T = T}

variable [Countable A]

omit [MeasurableSpace E] in
theorem Along.ordered_iff (v : Along p (direction ∘ f) V) (w : Along p (direction ∘ f) W)
    (hs : s ∈ p.active) (ht : t ∈ p.active) : V s ≤ W s ↔ V t ≤ W t := by
  obtain ⟨u,hu⟩ := p.connected (p.cell_m s) hs ht
  rw [← v.product hu,← w.product hu]
  exact ordered f u

theorem Compatible.constant_rank (v : Compatible p Y f V) (hs : s ∈ p.active)
    (ht : t ∈ p.active) : finrank ℝ (V s) = finrank ℝ (V t) := by
  obtain ⟨u,hu⟩ := p.connected (p.cell_m s) hs ht
  rw [← v.along.product hu]
  exact rank f u (V t)

theorem Compatible.compare (v : Compatible p Y f V) (w : Compatible p Y f W)
    (hs : s ∈ p.active) : V s ≤ W s ↔ V ≤ W := by
  refine ⟨fun le t => ?_,fun le => le s⟩
  by_cases ht : t ∈ p.active
  · exact (v.along.ordered_iff w.along hs ht).mp le
  rw [v.outside t ht]
  exact bot_le

def evaluate (s : ℕ) (hs : s ∈ p.active) (V : Family p Y f) : Kernel p Y f s :=
  ⟨V.1 s,V.2.inside _ hs,fun _ hw => V.2.along.product (p.first_route hw)⟩

theorem evaluate_injective (hs : s ∈ p.active) :
    Function.Injective (evaluate s hs (f := f) (Y := Y)) := by
  intro v w h
  have e : v.1 s = w.1 s := congrArg Subtype.val h
  exact Subtype.ext (le_antisymm ((v.2.compare w.2 hs).mp e.le)
    ((w.2.compare v.2 hs).mp e.ge))

variable [MeasurableSingletonClass A]

theorem evaluate_surjective (a : Atlas p Y f) (hs : s ∈ p.active) :
    Function.Surjective (evaluate s hs (f := f) (Y := Y)) := by
  intro T
  have loop : Fixed p (p.cell s) (direction ∘ f) T.1 :=
    p.first_fixed T.2.2
  obtain ⟨V,tr⟩ := loop.extend (p.prior s) hs
  have edges := tr.along (p.cell_m s) hs
  obtain ⟨x,hx,h⟩ := p.witness hs tr.here
  have vs : V s = T.1 := by simpa only [show p.state x = s from hx] using h hx
  let W := fun t => if t ∈ p.active then V t else ⊥
  have val (t : ℕ) (ht : t ∈ p.active) : W t = V t := if_pos ht
  have ok : Compatible p Y f W := by
    refine ⟨?_,?_,fun t ht => if_neg ht⟩
    · intro t ht
      rw [val t ht]
      exact (edges.ordered_iff a.tangent hs ht).mp (by rw [vs]; exact T.2.1)
    intro i b j e
    rw [val i (p.route_left e),val j (p.route_right e)]
    exact edges _ _ _ e
  exact ⟨⟨W,ok⟩,Subtype.ext ((val s hs).trans vs)⟩

def restriction (a : Atlas p Y f) (hs : s ∈ p.active) : Family p Y f ≃o Kernel p Y f s where
  toEquiv := Equiv.ofBijective (evaluate s hs) ⟨evaluate_injective hs,evaluate_surjective a hs⟩
  map_rel_iff' := fun {v w} => v.2.compare w.2 hs

@[simp] theorem restriction_val (a : Atlas p Y f) (hs : s ∈ p.active) (V : Family p Y f) :
    (restriction a hs V).1 = V.1 s := rfl

end CutOverlaps.History.Junction
end
