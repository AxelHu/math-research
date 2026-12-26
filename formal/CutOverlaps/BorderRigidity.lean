import CutOverlaps.BorderSideLaws
import CutOverlaps.BorderWordEntropy
import CutOverlaps.JunctionCompatibility

/-! If the one-block entropy vanished, the posterior on each realized word would have mass one. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {d : A → E ≃ᵃ[ℝ] E} {α β : E} {a b : List A}

variable {I : Type*} {K : I → Word A n} {i j : ℕ}

variable [Fintype A] [MeasurableSingletonClass A] [Nonempty A]

theorem certain (e : price p K = 0) :
    ∀ᵐ x ∂p.μ, (single p K).probability (Scheme.raw A n) x = 1 := by
  let L := single p K
  let R := Scheme.raw A n
  have it := (L.cost R (Report.uniform _ _).1).1
  have z := (integral_eq_zero_iff_of_nonneg (L.surprise_nn R) it).mp e
  filter_upwards [z,L.positive R] with x hx px
  change -Real.log (L.probability R x).toReal / Real.log 2 = 0 at hx
  apply (ENNReal.toReal_eq_one_iff _).mp
  apply Real.log_injOn_pos px (show (1:ℝ) ∈ Ioi 0 from mem_Ioi.mpr zero_lt_one)
  rw [Real.log_one]
  exact neg_eq_zero.mp ((div_eq_zero_iff.mp hx).resolve_right log_two_pos.ne')

def region (p : Law A) (K : I → Word A n) (a : I) : Set (Path A) :=
  {z | Slice.posterior p.μ (localView K) (z,.inr ())
    {x | block 0 n x = K a} = 1}

theorem region_m (p : Law A) (K : I → Word A n) (a : I) : MeasurableSet (region p K a) :=
  measurableSet_eq_fun
    (((Slice.posterior p.μ (localView K)).measurable_coe (Bridge.letters_m (K a))).comp
      (measurable_id.prodMk measurable_const)) measurable_const

theorem separated (p : Law A) (e : Function.Injective K) :
    Pairwise (Function.onFun Disjoint (region p K)) := by
  intro i j ne
  refine Set.disjoint_left.mpr fun z hi hj => ?_
  let μ := Slice.posterior p.μ (localView K) (z,.inr ())
  have a : ∀ᵐ x ∂μ, block 0 n x = K i :=
    (ae_iff_prob_eq_one (measurableSet_setOf.mp (Bridge.letters_m (K i)))).mpr hi
  have b : ∀ᵐ x ∂μ, block 0 n x = K j :=
    (ae_iff_prob_eq_one (measurableSet_setOf.mp (Bridge.letters_m (K j)))).mpr hj
  obtain ⟨x,h,k⟩ := (a.and b).exists
  exact ne (e (h.symm.trans k))

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! Each posterior region then contains almost every exterior arising with its word. Full support lets us cancel even very small word probabilities. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {d : A → E ≃ᵃ[ℝ] E} {α β : E} {a b : List A}

variable {I : Type*} {K : I → Word A n} {i j : ℕ}

variable [Fintype A] [MeasurableSingletonClass A] [Nonempty A]

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem word_pos (h : Full p) (w : Word A n) :
    p.μ {x | block 0 n x = w} ≠ 0 := by
  have r := h (List.ofFn w)
  rw [List.length_ofFn] at r
  have a : {x | block 0 n x = w} = {x | chunk n x = List.ofFn w} := by
    ext x
    rw [mem_setOf_eq,mem_setOf_eq,←Scheme.letters,List.ofFn_injective.eq_iff]
  rwa [a]

theorem contains (e : price p K = 0) (a : I) :
    p.μ {x | block 0 n x = K a} ≤
      (p.μ.restrict {x | block 0 n x = K a}).map (Bridge.exterior n) (region p K a) := by
  rw [Measure.map_apply (Bridge.exterior_m n) (region_m ..),
    Measure.restrict_apply (Bridge.exterior_m n (region_m ..))]
  apply measure_mono_ae
  filter_upwards [certain e] with x hx w
  change block 0 n x = K a at w
  change Slice.posterior p.μ (localView K) (localView K x)
    {y | block 0 n y = block 0 n x} = 1 at hx
  rw [show localView K x = (Bridge.exterior n x,label K (block 0 n x)) from rfl,w,hidden] at hx
  exact ⟨hx,w⟩

theorem lower (h : Full p) (e : price p K = 0) {C : ℝ≥0∞}
    (d : ∀ w : Word A n, (p.μ.restrict {x | block 0 n x = w}).map (Bridge.exterior n) ≤
      (p.μ {x | block 0 n x = w} * C) • joint p.μ 0) (a : I) :
    1 ≤ C * joint p.μ 0 (region p K a) := by
  have b := (contains e a).trans (d (K a) (region p K a))
  rw [Measure.smul_apply,smul_eq_mul,mul_assoc] at b
  apply (ENNReal.mul_le_mul_iff_right (word_pos h (K a)) (measure_ne_top _ _)).mp
  rwa [mul_one]

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! Uniform domination bounds the number of words that could be decoded almost surely from the common exterior alone. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {d : A → E ≃ᵃ[ℝ] E} {α β : E} {a b : List A}

variable {I : Type*} {K : I → Word A n} {i j : ℕ}

variable [Fintype A] [MeasurableSingletonClass A] [Nonempty A]

variable [Fintype I]

theorem capacity (h : Full p) (e : price p K = 0) {C : ℝ≥0∞}
    (d : ∀ w : Word A n, (p.μ.restrict {x | block 0 n x = w}).map (Bridge.exterior n) ≤
      (p.μ {x | block 0 n x = w} * C) • joint p.μ 0) (inj : Function.Injective K) :
    (Fintype.card I : ℝ≥0∞) ≤ C := by
  let μ := joint p.μ 0
  calc
    (Fintype.card I : ℝ≥0∞) = ∑ _ : I, (1 : ℝ≥0∞) := by simp
    _ ≤ ∑ a : I, C * μ (region p K a) :=
      Finset.sum_le_sum fun a _ => lower h e d a
    _ = C * μ (⋃ a, region p K a) := by
      rw [←Finset.mul_sum,measure_iUnion (separated p inj) (region_m p K),tsum_fintype]
    _ ≤ C * μ univ :=
      mul_le_mul_of_nonneg_left (measure_mono (subset_univ _)) (zero_le _)
    _ = C := by simp [μ]

theorem large (h : Full p) {C : ℝ≥0∞} (cf : C ≠ ∞)
    (d : ∀ w : Word A n, (p.μ.restrict {x | block 0 n x = w}).map (Bridge.exterior n) ≤
      (p.μ {x | block 0 n x = w} * C) • joint p.μ 0) (inj : Function.Injective K)
    (many : max C.toReal 1 < (Fintype.card I : ℝ)) : 0 < n ∧ 0 < price p K := by
  constructor
  · by_contra! bad
    have z : n = 0 := by omega
    subst n
    have l : Fintype.card I ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr
      ⟨fun a b => inj (funext fun i => Fin.elim0 i)⟩
    exact (not_lt.mpr (show (Fintype.card I : ℝ) ≤ 1 by exact_mod_cast l))
      ((le_max_right _ _).trans_lt many)
  apply lt_of_le_of_ne (nonneg _ _)
  intro e
  have l := ENNReal.toReal_mono cf (capacity h e.symm d inj)
  rw [ENNReal.toReal_natCast] at l
  exact not_lt.mpr l ((le_max_left _ _).trans_lt many)

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! A single unequal pair of maps on the intersection quotient forces a strict entropy gain. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {d : A → E ≃ᵃ[ℝ] E} {α β : E} {a b : List A}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E] {S : Similarities A E}

variable {P : Family p g.system.Y g.system.f}

theorem gain (h : Full p) (a : Spans g) (fin : p.active.Finite)
    (live : MemLp (Touch.h p) ∞ (joint p.μ 0))
    (len : u.length = v.length) (merge : blind g.f (join P) u v)
    (split : ¬blind g.f (meet P) u v) :
    g.system.speed p (join P) < g.system.rate P := by
  obtain ⟨C,cf,d⟩ := Touch.exterior p live
  obtain ⟨k,r⟩ := pow_unbounded_of_one_lt (max C.toReal 1) (show (1:ℝ) < 2 from one_lt_two)
  obtain ⟨u',v',q⟩ := first_pair a fin len merge split
  obtain ⟨n,K,base⟩ := binary h fin q
  obtain ⟨m,F,pack⟩ := repeated h fin base k
  have card : max C.toReal 1 < (Fintype.card (Fin k → Bool) : ℝ) := by
    simpa [Fintype.card_fun] using r
  obtain ⟨pm,z⟩ := large h cf (d m) (inject pack) card
  have c := div_pos (mul_pos z log_two_pos) (show (0:ℝ) < m from Nat.cast_pos.mpr pm)
  exact (lt_add_of_pos_right _ c).trans_le (difference h fin (ambient h a fin) pack pm)

theorem equal_length (h : Full p) (a : Spans g) (fin : p.active.Finite)
    (live : MemLp (Touch.h p) ∞ (joint p.μ 0))
    (flat : g.system.rate P ≤ g.system.speed p (join P))
    (len : u.length = v.length) (merge : blind g.f (join P) u v) :
    blind g.f (meet P) u v := by
  by_contra split
  exact flat.not_gt (gain h a fin live len merge split)

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! Reducing arbitrary lengths to equal lengths takes only one probe on the intersection quotient. No prescribed permutation of the state planes is needed. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {d : A → E ≃ᵃ[ℝ] E} {α β : E} {a b : List A}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

omit [MeasurableSpace A] in
theorem match_lengths (a : Spans g) (i : ∀ x, direction (g.f x) V = V)
    (merge : blind g.f V u v) (split : ¬blind g.f U u v) :
    ∃ r s : List A, r.length = s.length ∧ blind g.f V r s ∧ ¬blind g.f U r s := by
  obtain ⟨w,test⟩ := detects a (fun _ => U) (Set.finite_singleton 0) u v
  have clear := test 0 (Set.mem_singleton 0) split
  have back : blind g.f V v u := fun z => by simpa using V.neg_mem (merge z)
  refine ⟨(u ++ w) ++ v,(v ++ w) ++ u,?_,
    lift_blind (unchanged i _) (suffix merge w) back,different (extends_apart clear _ _)⟩
  simp only [List.length_append]
  omega

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! Conditioning on the endpoints lets the intersection quotient recover the actual map. Equality of sum maps implying equality of intersection maps gives the converse rate comparison. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {d : A → E ≃ᵃ[ℝ] E} {α β : E} {a b : List A}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E] {S : Similarities A E}

variable {T : Family p S.Y S.f}

theorem meet_charge (e : Ambient p S) (T : Family p S.Y S.f) (n : ℕ) :
    (S.scheme T).charge p.μ n ≤ Report.H p.μ (S.observable p (meet T) n) := by
  refine Report.conditional_finer (paid ..) (Report.uniform _ _).1 ?_
  filter_upwards with x
  filter_upwards [p.active_ae] with y hy ends eq
  apply ((S.scheme T).representative_eq n ends).mpr
  apply (S.scheme T).same_iff.mpr
  intro z _
  have incl : meet T ≤ T.val (p.state y) := sInf_le ⟨_,hy,rfl⟩
  exact incl ((e.observed (meet T) n y x).mp eq z)

theorem meet_rate (h : Full p) (fin : p.active.Finite) (e : Ambient p S)
    (T : Family p S.Y S.f) : S.rate T ≤ S.speed p (meet T) := by
  refine le_of_tendsto_of_tendsto (S.endpoint_limit T) (speed_limit e (meet_stable h fin T))
    (Eventually.of_forall fun n => ?_)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (meet_charge e T n) log_two_pos.le) (Nat.cast_nonneg _)

theorem same_cost (h : Full p) (fin : p.active.Finite) (e : Ambient p S)
    (eq : ∀ u v, blind S.f (join T) u v → blind S.f (meet T) u v) :
    S.speed p (meet T) ≤ S.speed p (join T) := by
  refine le_of_tendsto_of_tendsto (speed_limit e (meet_stable h fin T))
    (speed_limit e (join_stable h fin T)) (Eventually.of_forall fun n => ?_)
  have l : Report.H p.μ (S.observable p (meet T) n) ≤ Report.H p.μ (S.observable p (join T) n) := by
    refine (Report.finer (paid ..) ?_).2
    exact ae_of_all _ fun x => ae_of_all _ fun y r =>
      (e.observed _ _ _ _).mpr (eq _ _ ((e.observed _ _ _ _).mp r))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right l log_two_pos.le) (Nat.cast_nonneg _)

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! At a bounded cut, equality of rates is equivalent to exact rigidity for every pair of words, allowing arbitrary lengths. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {d : A → E ≃ᵃ[ℝ] E} {α β : E} {a b : List A}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E] {S : Similarities A E}

variable {P : Family p g.system.Y g.system.f}

theorem rigidity (h : Full p) (a : Spans g)
    (live : MemLp (Touch.h p) ∞ (joint p.μ 0)) (P : Family p g.system.Y g.system.f) :
    g.system.rate P = g.system.speed p (join P) ↔
      ∀ u v, blind g.f (join P) u v → blind g.f (meet P) u v := by
  have fin := (Touch.finite_of_ceiling p live).1
  have b := ambient h a fin
  constructor
  · intro flat u v merge
    by_contra split
    obtain ⟨r,s,l,e,f⟩ := match_lengths a (join_stable h fin P) merge split
    exact f (equal_length h a fin live flat.le l e)
  intro eq
  exact le_antisymm ((meet_rate h fin b P).trans (same_cost (T:=P) h fin b eq))
    (sum_bound h fin b P).2

theorem rigid_cost (h : Full p) (a : Spans g)
    (live : MemLp (Touch.h p) ∞ (joint p.μ 0)) (hs : s ∈ p.active)
    (flat : g.system.rate P = g.system.speed p (join P)) :
    B p g.system ≤ dimension (P.val s) + g.system.rate P / Trip.chi p g.system.ρ := by
  have fin := (Touch.finite_of_ceiling p live).1
  have b := ambient h a fin
  have eq := (rigidity h a live P).mp flat
  have l := same_cost (T:=P) h fin b eq
  have i : meet P ≤ P.val s := sInf_le ⟨_,hs,rfl⟩
  refine (upper b (b.stable (meet_stable h fin P))).trans (add_le_add ?_ ?_)
  · unfold dimension
    exact_mod_cast Submodule.finrank_mono i
  exact div_le_div_of_nonneg_right (l.trans_eq flat.symm)
    (Trip.chi_pos p g.system.pos g.system.small).le

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! Strict cost for every genuinely improving family, with the number of distinct state planes as coefficient. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {d : A → E ≃ᵃ[ℝ] E} {α β : E} {a b : List A}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E] {S : Similarities A E}

variable {P : Family p g.system.Y g.system.f}

theorem strict (h : Full p) (a : Spans g)
    (live : MemLp (Touch.h p) ∞ (joint p.μ 0)) (hs : s ∈ p.active)
    (wins : dimension (P.val s) + g.system.rate P / Trip.chi p g.system.ρ < B p g.system) :
    B p g.system < (P.val '' p.active).ncard * dimension (P.val s) +
      g.system.rate P / Trip.chi p g.system.ρ := by
  have fin := (Touch.finite_of_ceiling p live).1
  obtain ⟨b,l⟩ := sum_bound h fin (ambient h a fin) P
  have lt := l.lt_of_ne (fun e => wins.not_ge (rigid_cost h a live hs e.symm))
  refine b.trans_lt (add_lt_add_of_le_of_lt ?_
    (div_lt_div_of_pos_right lt (Trip.chi_pos p g.system.pos g.system.small)))
  unfold dimension
  exact_mod_cast join_rank fin P hs

theorem integer_gap (h : Full p) (a : Spans g)
    (live : MemLp (Touch.h p) ∞ (joint p.μ 0))
    (l : actual p g.system < B p g.system) :
    ∃ k : ℕ, (k : ℝ) < actual p g.system ∧
      B p g.system < actual p g.system + ((p.active.ncard:ℝ)-1) * k := by
  have fin := (Touch.finite_of_ceiling p live).1
  obtain ⟨x,hx⟩ := p.active_ae.exists
  obtain ⟨P,m⟩ := ((g.compatible p).least _ hx).1
  have e := ambient h a fin
  refine ⟨_,rank_below e g.bounded P hx m (l.trans_le (capped e)),?_⟩
  change dimension (P.val (p.state x)) + g.system.rate P / Trip.chi p g.system.ρ =
    actual p g.system at m
  have c := strict h a live hx (m.trans_lt l)
  have z : (P.val '' p.active).ncard * finrank ℝ (P.val (p.state x)) ≤
      p.active.ncard * finrank ℝ (P.val (p.state x)) :=
    Nat.mul_le_mul_right _ (ncard_image_le fin)
  have v := Nat.cast_le (α:=ℝ) |>.mpr z
  rw [Nat.cast_mul,Nat.cast_mul] at v
  unfold dimension at c m
  linarith only [c,m,v]

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! In every dimension above one, the ceiling bound with at least two states is strict under an essentially bounded cut. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {d : A → E ≃ᵃ[ℝ] E} {α β : E} {a b : List A}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E] {S : Similarities A E}

variable {P : Family p g.system.Y g.system.f}

theorem strict_ceiling (h : Full p) (a : Spans g)
    (live : MemLp (Touch.h p) ∞ (joint p.μ 0))
    (top : B p g.system = finrank ℝ E)
    (hd : 2 ≤ finrank ℝ E) (hm : 2 ≤ p.active.ncard) :
    (ceiling (finrank ℝ E) p.active.ncard : ℝ) < actual p g.system := by
  by_contra! u
  have lt : actual p g.system < B p g.system := by
    rw [top]
    exact u.trans_lt (Nat.cast_lt.mpr (ceiling_lt hd hm))
  obtain ⟨k,lo,up⟩ := integer_gap h a live lt
  rw [top] at up
  obtain ⟨eq,condition⟩ := squeezed (show 0 < p.active.ncard by omega) up.le lo u
  obtain ⟨e₁,e₂⟩ := condition hm
  rw [eq,←e₁,e₂,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at up
  linarith only [up]

theorem boundary (h : Full p) (a : Spans g)
    (live : MemLp (Touch.h p) ∞ (joint p.μ 0))
    (top : B p g.system = finrank ℝ E) (hm : 2 ≤ p.active.ncard)
    (hk : 1 ≤ k) (hd : finrank ℝ E = p.active.ncard*k+1) :
    (k:ℝ) + 1 < actual p g.system := by
  have two : 2 ≤ finrank ℝ E := by
    rw [hd]
    have z := Nat.mul_pos (by omega : 0 < p.active.ncard) hk
    omega
  refine lt_of_le_of_lt ?_ (strict_ceiling h a live top two hm)
  suffices k+1 ≤ ceiling (finrank ℝ E) p.active.ncard by exact_mod_cast this
  apply Nat.succ_le_of_lt
  apply Nat.lt_ceil.mpr
  rw [lt_div_iff₀ (by positivity : (0:ℝ) < p.active.ncard),hd,Nat.cast_add,
    Nat.cast_mul,Nat.cast_one]
  linarith

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! The equality case for the square integral needs no additional integrability hypothesis: the stated positive value already provides it. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {d : A → E ≃ᵃ[ℝ] E} {α β : E} {a b : List A}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E] {S : Similarities A E}

variable {P : Family p g.system.Y g.system.f}

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem energy_ceiling (hm : 0 < p.active.ncard)
    (energy : ∫ x, Touch.h p x ^ 2 ∂joint p.μ 0 = (p.active.ncard : ℝ)) :
    MemLp (Touch.h p) ∞ (joint p.μ 0) := by
  have m : Measurable (Touch.h p) := (p.μ.measurable_rnDeriv _).ennreal_toReal
  refine Touch.bounded_of_energy p ((memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr ?_) energy
  by_contra no
  exact (Nat.cast_ne_zero.mpr hm.ne' : (p.active.ncard : ℝ) ≠ 0)
    (energy.symm.trans (integral_undef no))

theorem square (h : Full p) (a : Spans g)
    (energy : ∫ x, Touch.h p x ^ 2 ∂joint p.μ 0 = (p.active.ncard : ℝ))
    (top : B p g.system = finrank ℝ E) (hm : 2 ≤ p.active.ncard)
    (hk : 1 ≤ k) (hd : finrank ℝ E = p.active.ncard*k+1) :
    (k:ℝ) + 1 < actual p g.system :=
  boundary h a (energy_ceiling (by omega) energy) top hm hk hd

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! Exterior events that contain almost every exterior of a prescribed word. No pointwise lower bound on its conditional probability is imposed. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m i k r : ℕ} {w : Word A n} {B : Set (Path A)}
variable {x y z : Path A} {c d u v : ℝ} {I : Type*}

def captured (p : Law A) {n : ℕ} (w : Word A n) (B : Set (Path A)) :=
  ∀ᵐ x ∂p.μ, block 0 n x = w → Bridge.exterior n x ∈ B

def budget (p : Law A) (n : ℕ) (c : ℝ) :=
  ∀ w : Word A n, ∀ B : Set (Path A), MeasurableSet B → captured p w B →
    1 ≤ c * (joint p.μ 0).real B

def sparse (p : Law A) := ∀ b : ℕ, 0 < b →
  ∃ r : ℕ, ∃ c : ℝ, 0 ≤ c ∧ c < 2^r ∧ budget p ((r+1)*b) c

variable [Fintype A] [Nonempty A] [MeasurableSingletonClass A] {K : I → Word A n}

theorem known (e : price p K = 0) (a : I) :
    captured p (K a) (region p K a) := by
  filter_upwards [certain e] with x hx hw
  change Slice.posterior p.μ (localView K) (localView K x)
    {y | block 0 n y = block 0 n x} = 1 at hx
  rw [show localView K x = (Bridge.exterior n x,label K (block 0 n x)) from rfl,hw,hidden] at hx
  exact hx

theorem count [Fintype I] (b : budget p n c) (hc : 0 ≤ c)
    (e : price p K = 0) (inj : Function.Injective K) :
    (Fintype.card I : ℝ) ≤ c := by
  let μ := joint p.μ 0
  calc
    (Fintype.card I : ℝ) = ∑ _ : I, (1 : ℝ) := by simp
    _ ≤ ∑ a : I, c * μ.real (region p K a) :=
      Finset.sum_le_sum fun a _ => b _ _ (region_m ..) (known e a)
    _ = c * μ.real (⋃ a, region p K a) := by
      rw [←Finset.mul_sum,measureReal_iUnion_fintype (separated p inj) (region_m p K)]
    _ ≤ c * μ.real univ :=
      mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) hc
    _ = c := by simp [μ]

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! Track a fixed linear word length along the binary repetition. One initial block is fixed, followed by r free choices. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {d : A → E ≃ᵃ[ℝ] E} {α β : E} {a b : List A}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E] {S : Similarities A E}

variable {P : Family p g.system.Y g.system.f}

variable {I J : Type*} {K : I → Word A n} {F : J → Word A m}

variable {r : ℕ} {c : ℝ}

theorem strings (h : Full p) (fin : p.active.Finite)
    {K : Bool → Word A n} (q : Pack P K) (r : ℕ) :
    ∃ F : (Fin r → Bool) → Word A ((r+1)*n), Pack P F := by
  induction r with
  | zero =>
    rw [zero_add,one_mul]
    exact ⟨fun _ => K false,⟨fun _ _ => q.merged false false,
      fun i j ne => (ne (Subsingleton.elim _ _)).elim⟩⟩
  | succ r ih =>
    obtain ⟨F,b⟩ := ih
    let f : (Fin (r+1) → Bool) → Bool × (Fin r → Bool) := fun i => (i 0,fun j => i j.succ)
    have e : Function.Injective f := by
      intro i j o
      funext l
      refine Fin.cases ?_ ?_ l
      · exact congrArg Prod.fst o
      exact fun l => congrFun (congrArg Prod.snd o) l
    rw [Nat.succ_mul (r+1),Nat.add_comm _ n]
    exact ⟨_,recode (stack h fin q b) e⟩

theorem long_enough (h : Full p) (fin : p.active.Finite)
    (thin : sparse p) {K : Bool → Word A n} (q : Pack P K) :
    ∃ m : ℕ, ∃ r : ℕ, ∃ F : (Fin r → Bool) → Word A m, Pack P F ∧ 0 < m ∧ 0 < price p F := by
  have pn : 0 < n := by
    by_contra! z
    have eq : K false = K true := funext fun i => False.elim
      (not_lt.mpr z ((Nat.zero_le i.val).trans_lt i.isLt))
    exact Bool.false_ne_true (inject q eq)
  obtain ⟨r,c,hc,small,b⟩ := thin n pn
  obtain ⟨F,d⟩ := strings h fin q r
  refine ⟨_,r,F,d,Nat.mul_pos (Nat.succ_pos _) pn,lt_of_le_of_ne (nonneg _ _) ?_⟩
  intro z
  have bad := count b hc z.symm (inject d)
  exact small.not_ge (by simpa [Fintype.card_fun] using bad)

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! Rigidity under a subexponential capacity bound, reduced to a single linear sequence of word lengths. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {d : A → E ≃ᵃ[ℝ] E} {α β : E} {a b : List A}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E] {S : Similarities A E}

variable {P : Family p g.system.Y g.system.f}

variable {I J : Type*} {K : I → Word A n} {F : J → Word A m}

variable {r : ℕ} {c : ℝ}

theorem rigid_of_sparse (h : Full p) (a : Spans g) (fin : p.active.Finite)
    (thin : sparse p) (P : Family p g.system.Y g.system.f) :
    g.system.rate P = g.system.speed p (join P) ↔
      ∀ u v, blind g.f (join P) u v → blind g.f (meet P) u v := by
  have b := ambient h a fin
  constructor
  · intro flat u v merge
    by_contra split
    obtain ⟨r,s,l,e,f⟩ := match_lengths a (join_stable h fin P) merge split
    obtain ⟨u',v',q⟩ := first_pair a fin l e f
    obtain ⟨n,K,base⟩ := binary h fin q
    obtain ⟨m,k,F,pack,pm,z⟩ := long_enough h fin thin base
    have c := div_pos (mul_pos z log_two_pos) (show (0:ℝ) < m from Nat.cast_pos.mpr pm)
    exact flat.not_gt ((lt_add_of_pos_right _ c).trans_le (difference h fin b pack pm))
  intro eq
  exact le_antisymm ((meet_rate h fin b P).trans (same_cost (T:=P) h fin b eq))
    (sum_bound h fin b P).2

end CutOverlaps.History.Junction.Cost.Sharp
end
