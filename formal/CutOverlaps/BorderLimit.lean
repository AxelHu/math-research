import CutOverlaps.BorderIntersections

/-! A collision cannot occur when the conditional cost is zero. A common preceding past and an identical following future give a point in two disjoint posterior regions. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Cost.Sharp.Intersection

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m k : ℕ} {u : Word A n} {x y z : Path A}

variable [Fintype A] [MeasurableSingletonClass A] [Nonempty A] {I : Type*}

theorem collision_charge (a : PairwiseOverlap p) {K : I → Word A n}
    (h : Function.Injective K) {i j : I} (ne : i ≠ j)
    (b : collision p (K i) (K j)) : 0 < price p K := by
  refine lt_of_le_of_ne (nonneg _ _) (fun e => ?_)
  have qi := known e.symm i
  have qj := known e.symm j
  obtain ⟨U,full,both⟩ := common_past a (qi.and qj)
  obtain ⟨x,hx,y,hy,st,bx,by',eq⟩ := b U full
  obtain ⟨z,⟨l,_⟩,⟨_,r⟩⟩ := both x hx y hy st
  have left := l ((Bridge.first_glue z x).1.trans bx)
  have right := r ((Bridge.first_glue z y).1.trans by')
  rw [same_exterior z eq] at left
  exact disjoint_left.mp (separated p h ne) left right

theorem charge (h : Full p) (fin : p.active.Finite) (a : PairwiseOverlap p)
    (hs : t ∈ p.active) (pos : Positive p t) :
    ∃ r : ℕ, ∀ n : ℕ, ∀ K : (Fin r → Bool) → Word A n,
      Function.Injective K → 0 < price p K := by
  obtain ⟨T⟩ := deterministic a
  obtain ⟨r,dup⟩ := T.duplicate fin
  refine ⟨r,fun n K k => ?_⟩
  obtain ⟨i,j,ne,e⟩ := dup n K
  exact collision_charge a k ne (force_collision h fin hs pos T e)

end CutOverlaps.History.Junction.Cost.Sharp.Intersection
end

/-! The finite-intersection rigidity criterion. The two hypotheses are imposed on the actual half-line density, and the conclusion compares the original rates and all exact quotient maps. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Cost.Sharp.Intersection

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m k : ℕ} {u : Word A n} {x y z : Path A}

open Similarities Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]
variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E]
variable {g : SimInput A E}

theorem rigid (h : Full p) (a : Spans g) (fin : p.active.Finite)
    (pairs : PairwiseOverlap p) (ht : t ∈ p.active) (v : Positive p t)
    (P : Family p g.system.Y g.system.f) :
    g.system.rate P = g.system.speed p (join P) ↔
      ∀ u v, blind g.f (join P) u v → blind g.f (meet P) u v := by
  have b := ambient h a fin
  constructor
  · intro flat u v' merge
    by_contra ne
    obtain ⟨r,s,l,e,f⟩ := match_lengths a (join_stable h fin P) merge ne
    obtain ⟨u',v'',q⟩ := first_pair a fin l e f
    obtain ⟨n,K,base⟩ := binary h fin q
    have pn : 0 < n := by
      by_contra! z
      have eq : K false = K true := funext fun i =>
        False.elim (not_lt.mpr z ((Nat.zero_le i.val).trans_lt i.isLt))
      exact Bool.false_ne_true (inject base eq)
    obtain ⟨m,force⟩ := charge h fin pairs ht v
    obtain ⟨F,pack⟩ := strings h fin base m
    have cost := force _ F (inject pack)
    have pm := Nat.mul_pos (Nat.succ_pos m) pn
    have gap := div_pos (mul_pos cost log_two_pos)
      (Nat.cast_pos.mpr pm : (0:ℝ) < ((m+1)*n:ℕ))
    exact flat.not_gt ((lt_add_of_pos_right _ gap).trans_le (difference h fin b pack pm))
  intro eq
  exact le_antisymm ((meet_rate h fin b P).trans (same_cost (T := P) h fin b eq))
    (sum_bound h fin b P).2

theorem rigid_all (h : Full p) (a : Spans g) (fin : p.active.Finite)
    (b : ∀ s ∈ p.active, Positive p s)
    (P : Family p g.system.Y g.system.f) :
    g.system.rate P = g.system.speed p (join P) ↔
      ∀ u v, blind g.f (join P) u v → blind g.f (meet P) u v := by
  obtain ⟨x,hx⟩ := p.active_ae.exists
  exact rigid h a fin (all_overlap b) hx (b _ hx) P

end CutOverlaps.History.Junction.Cost.Sharp.Intersection
end

/-! Rows of an arbitrary measurable nonnegative version of the cut density are carried by the canonical positive-density sections on a common conull set of futures. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Cost.Sharp.Intersection

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m k : ℕ} {u : Word A n} {x y z : Path A}

open CommonStates.Process
variable {h : Stream A × Stream A → ℝ}

structure Density (p : Law A) (h : Stream A × Stream A → ℝ) : Prop where
  measurable : Measurable h
  nonnegative : ∀ z, 0 ≤ h z
  law : p.pair = (p.pair.fst.prod p.pair.snd).withDensity (fun z => ENNReal.ofReal (h z))

def row (p : Law A) (h : Stream A × Stream A → ℝ) (y : Stream A) :=
  p.pair.fst.withDensity (fun x => ENNReal.ofReal (h (x,y)))

theorem Density.canonical (d : Density p h) :
    ∀ᵐ z ∂p.pair.fst.prod p.pair.snd, h z = Touch.h p (sew z) := by
  have rn : p.pair.rnDeriv (p.pair.fst.prod p.pair.snd) =ᵐ[p.pair.fst.prod p.pair.snd]
      (fun z => ENNReal.ofReal (h z)) := by
    nth_rw 3 [d.law]
    exact Measure.rnDeriv_withDensity (p.pair.fst.prod p.pair.snd) d.measurable.ennreal_ofReal
  have a : ∀ᵐ z ∂p.pair.fst.prod p.pair.snd,
      p.pair.rnDeriv (p.pair.fst.prod p.pair.snd) z =
        p.μ.rnDeriv (joint p.μ 0) (sew z) := by
    have m : MeasurableSet {z | p.pair.rnDeriv (p.pair.fst.prod p.pair.snd) z =
        p.μ.rnDeriv (joint p.μ 0) (sew z)} :=
      measurableSet_eq_fun (p.pair.measurable_rnDeriv _)
        ((p.μ.measurable_rnDeriv _).comp sew_m)
    nth_rw 2 [←Touch.split p]
    rw [ae_map_iff (m_cut _).aemeasurable m]
    filter_upwards [Touch.identity p] with x e
    rw [sew_cut]
    exact e
  filter_upwards [a,rn] with z e f
  change _ = (p.μ.rnDeriv _ _).toReal
  rw [←e,f,ENNReal.toReal_ofReal (d.nonnegative z)]

theorem Density.carried (d : Density p h) :
    ∀ᵐ y ∂p.pair.snd, ∀ᵐ x ∂row p h y, x ∈ support p y := by
  have m : MeasurableSet {z | h z = Touch.h p (sew z)} :=
    measurableSet_eq_fun d.measurable ((p.μ.measurable_rnDeriv _).ennreal_toReal.comp sew_m)
  have e := (Measure.ae_prod_iff_ae_ae m).mp d.canonical
  have r : ∀ᵐ y ∂p.pair.snd, ∀ᵐ x ∂p.pair.fst, h (x,y) = Touch.h p (sew (x,y)) :=
    (Measure.ae_ae_comm (p := fun x y => h (x,y) = Touch.h p (sew (x,y))) m).mp e
  filter_upwards [r] with y hy
  have my : Measurable (fun x => h (x,y)) := d.measurable.comp measurable_prodMk_right
  rw [row,ae_withDensity_iff my.ennreal_ofReal]
  filter_upwards [hy] with x hx a
  change 0 < Touch.h p (sew (x,y))
  rw [←hx]
  exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr a)

theorem row_ac (p : Law A) (h : Stream A × Stream A → ℝ) (y : Stream A)
    {μ : Measure (Stream A)} (a : μ ≤ row p h y) : μ ≪ p.pair.fst :=
  (Measure.absolutelyContinuous_of_le a).trans (withDensity_absolutelyContinuous _ _)

end CutOverlaps.History.Junction.Cost.Sharp.Intersection
end

/-! A single past subprobability dominated by the rows of almost every future in a state forces a positive limiting intersection there. A pairwise minorant, with no uniform mass requirement, gives pairwise overlap. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Cost.Sharp.Intersection

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m k : ℕ} {u : Word A n} {x y z : Path A}

variable {h : Stream A × Stream A → ℝ}

theorem Density.positive (d : Density p h) (hs : s ∈ p.active)
    {μ : Measure (Stream A)} (pos : 0 < μ univ) (small : μ univ ≤ 1)
    (works : ∀ᵐ y ∂futureLaw p s, μ ≤ row p h y) : Positive p s := by
  letI := probability hs
  letI : IsFiniteMeasure μ := ⟨small.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨z,hz⟩ := works.exists
  have ac := row_ac p h z hz
  have carried : ∀ᵐ y ∂futureLaw p s, ∀ᵐ x ∂row p h y, x ∈ support p y := by
    rw [futureLaw,ProbabilityTheory.cond,
      Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))]
    exact ae_restrict_of_ae d.carried
  have rect : ∀ᵐ y ∂futureLaw p s, ∀ᵐ x ∂μ, x ∈ support p y := by
    filter_upwards [works,carried] with y hy a
    exact ae_mono hy a
  have b : ∀ᵐ x ∂μ, x ∈ core p s := by
    filter_upwards [(Measure.ae_ae_comm (p := fun x y => x ∈ support p y) (support_m p)).mpr rect]
      with x hx
    exact (core_iff hs x).mpr hx
  apply (positive_iff hs).mpr
  intro z
  have v : μ univ ≤ μ (core p s) :=
    measure_mono_ae (b.mono (fun _ a _ => a))
  exact pos.not_ge (v.trans_eq (ac z))

theorem Density.pairs (d : Density p h) {U : Set (Stream A)}
    (conull : ∀ᵐ y ∂p.pair.snd, y ∈ U)
    (works : ∀ y ∈ U, ∀ z ∈ U, p.right y = p.right z →
      ∃ μ : Measure (Stream A), 0 < μ univ ∧ μ ≤ row p h y ∧ μ ≤ row p h z) :
    PairwiseOverlap p := by
  refine ⟨_,conull.and d.carried,?_⟩
  rintro y ⟨hy,ay⟩ z ⟨hz,az⟩ same
  obtain ⟨μ,pos,l,r⟩ := works y hy z hz same
  refine pos_iff_ne_zero.mpr fun e => pos.not_ge ?_
  have b : μ univ ≤ μ (support p y ∩ support p z) := by
    apply measure_mono_ae
    filter_upwards [ae_mono l ay,ae_mono r az] with x hx hx' _
    exact ⟨hx,hx'⟩
  exact b.trans_eq (row_ac p h y l e)

theorem Density.finite (d : Density p h) {U : Set (Stream A)}
    (conull : ∀ᵐ y ∂p.pair.snd, y ∈ U)
    (works : ∀ T : Finset (Stream A), T.Nonempty → (∀ y ∈ T, y ∈ U) →
      (∀ y ∈ T, ∀ z ∈ T, p.right y = p.right z) →
      ∃ μ : Measure (Stream A), 0 < μ univ ∧ ∀ y ∈ T, μ ≤ row p h y) :
    PairwiseOverlap p := by
  refine d.pairs conull ?_
  intro y hy z hz same
  have u : ∀ w ∈ ({y,z} : Finset (Stream A)), w ∈ U := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro w (rfl|rfl) <;> assumption
  have eq : ∀ w ∈ ({y,z} : Finset (Stream A)), p.right w = p.right z := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro w (rfl|rfl)
    · exact same
    rfl
  obtain ⟨μ,pos,b⟩ := works {y,z} ⟨y,by simp⟩ u
    (fun w hw w' hw' => (eq w hw).trans (eq w' hw').symm)
  exact ⟨μ,pos,b y (by simp),b z (by simp)⟩

end CutOverlaps.History.Junction.Cost.Sharp.Intersection
end

/-! Each finite average is positive for every active state, without a minorant or a pairwise assumption. A null average would exclude that entire state under the actual cut law. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Cost.Sharp.Intersection

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m k : ℕ} {u : Word A n} {x y z : Path A}

theorem cut_carried (p : Law A) :
    ∀ᵐ z ∂p.pair, z.1 ∈ support p z.2 := by
  apply (ae_map_iff (μ := p.μ) (CommonStates.Process.m_cut (Λ := A) 0).aemeasurable
    (support_m p)).mpr
  filter_upwards [Measure.rnDeriv_pos p.ac,
    p.ac.ae_le (p.μ.rnDeriv_lt_top (joint p.μ 0))] with x hx v
  change 0 < Touch.h p (sew (CommonStates.Process.cut 0 x))
  rw [sew_cut]
  exact ENNReal.toReal_pos hx.ne' v.ne

theorem finite_positive (hs : s ∈ p.active) (j : ℕ) : 0 < w p s j := by
  letI := probability hs
  rw [powers hs]
  have nn (x : Stream A) : 0 ≤ likelihood p s x := measureReal_nonneg
  have it : Integrable (fun x => (likelihood p s x)^j) p.pair.fst := by
    apply Bridge.unit_int ((likelihood_m hs).pow_const j)
    intro x
    rw [abs_of_nonneg (pow_nonneg (nn x) _)]
    exact pow_le_one₀ (nn x) measureReal_le_one
  by_contra! le
  have eq := le.antisymm (integral_nonneg (fun x => pow_nonneg (nn x) j))
  have zero := (integral_eq_zero_iff_of_nonneg (fun x => pow_nonneg (nn x) j) it).mp eq
  let D := {z : Stream A × Stream A | z.1 ∈ support p z.2} ∩ Prod.snd ⁻¹' level p s
  have m : MeasurableSet D := (support_m p).inter (measurable_snd (level_m p s))
  have empty : ∀ᵐ z ∂p.pair.fst.prod p.pair.snd, z ∉ D := by
    rw [Measure.ae_prod_iff_ae_ae m.compl]
    filter_upwards [zero] with x hx
    have v : likelihood p s x = 0 :=
      le_antisymm (le_of_not_gt fun pos => (pow_pos pos j).ne' hx) (nn _)
    have a : ∀ᵐ y ∂futureLaw p s, x ∉ support p y := by
      rw [ae_iff]
      simpa using (measureReal_eq_zero_iff (measure_ne_top _ _)).mp v
    rw [futureLaw,ProbabilityTheory.cond,
      Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)),
      ae_restrict_iff' (level_m p s)] at a
    exact a.mono (fun _ b e => b e.2 e.1)
  have e : p.pair.snd (level p s) = 0 := by
    rw [Measure.snd,Measure.map_apply measurable_snd (level_m p s)]
    apply nonpos_iff_eq_zero.mp
    refine (measure_mono_ae (t := ∅) ?_).trans_eq measure_empty
    filter_upwards [p.domination.ae_le empty,cut_carried p] with z a b y
    exact (a ⟨b,y⟩).elim
  exact hs ((level_mass p s).symm.trans e)

end CutOverlaps.History.Junction.Cost.Sharp.Intersection
end

/-! At the sharp lower boundary every finite average intersection stays positive, yet every limit vanishes. The ceiling form also covers dimensions not specified in advance by a rank parameter. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Cost.Sharp.Intersection

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m k : ℕ} {u : Word A n} {x y z : Path A}

open Similarities Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]
variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E]
variable {g : SimInput A E}

theorem strict (h : Full p) (a : Spans g) (fin : p.active.Finite)
    (pairs : PairwiseOverlap p) (ht : t ∈ p.active) (v : Positive p t)
    (smaller : actual p g.system < B p g.system) :
    ∃ r : ℕ, (r:ℝ) < actual p g.system ∧
      B p g.system < actual p g.system + ((p.active.ncard:ℝ)-1) * r := by
  have e := ambient h a fin
  obtain ⟨P,m⟩ := ((g.compatible p).least _ ht).1
  refine ⟨_,rank_below e g.bounded P ht m (smaller.trans_le (capped e)),?_⟩
  change dimension (P.val t) + g.system.rate P / Trip.chi p g.system.ρ =
    actual p g.system at m
  obtain ⟨b,l⟩ := sum_bound h fin e P
  have pos := Trip.chi_pos p g.system.pos g.system.small
  have lt : g.system.speed p (join P) < g.system.rate P := by
    refine l.lt_of_ne ?_
    intro flat
    have eq := (rigid h a fin pairs ht v P).mp flat.symm
    have q := same_cost (T := P) h fin e eq
    have i : meet P ≤ P.val t := sInf_le ⟨_,ht,rfl⟩
    apply smaller.not_ge
    rw [←m]
    refine (upper e (e.stable (meet_stable h fin P))).trans (add_le_add ?_
      (div_le_div_of_nonneg_right (q.trans_eq flat) pos.le))
    unfold dimension
    exact_mod_cast Submodule.finrank_mono i
  have r : dimension (join P) ≤ p.active.ncard * dimension (P.val t) := by
    unfold dimension
    exact_mod_cast (join_rank fin P ht).trans (Nat.mul_le_mul_right _ (ncard_image_le fin))
  have c := b.trans_lt (add_lt_add_of_le_of_lt r (div_lt_div_of_pos_right lt pos))
  unfold dimension at c m
  linarith only [c,m]

theorem boundary (h : Full p) (a : Spans g) (fin : p.active.Finite)
    (pairs : PairwiseOverlap p) (top : B p g.system = finrank ℝ E)
    (hd : 2 ≤ finrank ℝ E) (hm : 2 ≤ p.active.ncard)
    (edge : actual p g.system ≤ ceiling (finrank ℝ E) p.active.ncard)
    (hs : s ∈ p.active) :
    (∀ j, 0 < w p s j) ∧ Tendsto (w p s) atTop (𝓝 0) := by
  refine ⟨finite_positive hs,?_⟩
  have zero : p.pair.fst (core p s) = 0 := by
    by_contra n
    have lt : actual p g.system < B p g.system := by
      rw [top]
      exact edge.trans_lt (Nat.cast_lt.mpr (ceiling_lt hd hm))
    obtain ⟨r,lo,up⟩ := strict h a fin pairs hs ((positive_iff hs).mpr n) lt
    rw [top] at up
    obtain ⟨eq,condition⟩ := squeezed (show 0 < p.active.ncard by omega) up.le lo edge
    obtain ⟨e₁,e₂⟩ := condition hm
    rw [eq,←e₁,e₂,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at up
    linarith only [up]
  simpa only [measureReal_def,zero,ENNReal.toReal_zero] using limit hs

theorem sharp_example (h : Full p) (a : Spans g) (fin : p.active.Finite)
    (pairs : PairwiseOverlap p) (top : B p g.system = finrank ℝ E)
    (hm : 2 ≤ p.active.ncard) (hk : 1 ≤ k) (hd : finrank ℝ E = p.active.ncard*k + 1)
    (edge : actual p g.system ≤ (k:ℝ)+1) (hs : s ∈ p.active) :
    (∀ j, 0 < w p s j) ∧ Tendsto (w p s) atTop (𝓝 0) := by
  have two : 2 ≤ finrank ℝ E := by
    have z := Nat.mul_pos (by omega : 0 < p.active.ncard) hk
    omega
  refine boundary h a fin pairs top two hm (edge.trans ?_) hs
  suffices k+1 ≤ ceiling (finrank ℝ E) p.active.ncard by exact_mod_cast this
  apply Nat.succ_le_of_lt
  apply Nat.lt_ceil.mpr
  rw [lt_div_iff₀ (by positivity : (0:ℝ) < p.active.ncard),hd,Nat.cast_add,
    Nat.cast_mul,Nat.cast_one]
  linarith

end CutOverlaps.History.Junction.Cost.Sharp.Intersection
end
