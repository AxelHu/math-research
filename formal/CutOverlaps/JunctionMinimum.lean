import CutOverlaps.JunctionRotations

/-! A submodular functional on a lattice of finite height
attains its minimum. Moving to a maximal strict improvement ensures
that intersecting with that improvement never raises the functional. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

theorem minimum {X : Type*} [Lattice X] [WellFoundedGT X]
    (rank : X → ℕ) (inc : StrictMono rank) {P : X → Prop} (f : X → ℝ)
    (sub : ∀ x y, P x → P y → P (x ⊓ y) ∧ P (x ⊔ y) ∧
      f (x ⊓ y) + f (x ⊔ y) ≤ f x + f y) (t : X) (ht : P t) :
    ∃ x, P x ∧ x ≤ t ∧ ∀ y, P y → y ≤ t → f x ≤ f y := by
  suffices ∀ n : ℕ, ∀ t : X, rank t = n → P t →
      ∃ x, P x ∧ x ≤ t ∧ ∀ y, P y → y ≤ t → f x ≤ f y from this (rank t) t rfl ht
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a e h
    let J := {b | P b ∧ b ≤ a ∧ f b < f a}
    by_cases no : J.Nonempty
    · obtain ⟨b,⟨pb,ba,lower⟩,maximal⟩ := wellFounded_gt.has_min J no
      have l : b < a := ba.lt_of_ne (fun eq => (ne_of_lt lower) (congrArg f eq))
      obtain ⟨x,px,xb,least⟩ := ih (rank b) ((inc l).trans_eq e) b rfl pb
      refine ⟨x,px,xb.trans ba,fun y py ya => ?_⟩
      obtain ⟨i,j,bound⟩ := sub b y pb py
      have upper : f b ≤ f (b ⊔ y) := by
        by_contra! u
        exact maximal (b ⊔ y) ⟨j,sup_le ba ya,u.trans lower⟩
          (lt_of_le_of_ne le_sup_left (fun eq => u.ne (congrArg f eq.symm)))
      linarith only [least _ i inf_le_left,upper,bound]
    exact ⟨a,h,le_rfl,fun y py ya => le_of_not_gt fun bad => no ⟨y,py,ya,bad⟩⟩

end Cost

end CutOverlaps.History.Junction
end

/-! Existence of the ordinary minimum for every invariant
quotient, with no continuity assumption on the entropy rate. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E]
    {S : Similarities A E}

omit [Fintype A] [Nonempty A] [FiniteDimensional ℝ E] [MeasurableSingletonClass A] [BorelSpace E] in
theorem stable_top (e : Ambient p S) : S.stable p ⊤ :=
  e.stable fun a => (Submodule.orderIsoMapComap (S.f a).linear).map_top

omit [Fintype A] [Nonempty A] [FiniteDimensional ℝ E] [MeasurableSingletonClass A] [BorelSpace E] in
theorem stable_bot (e : Ambient p S) : S.stable p ⊥ :=
  e.stable fun a => (Submodule.orderIsoMapComap (S.f a).linear).map_bot

theorem least (e : Ambient p S) (V : Submodule ℝ E) :
    ∃ B, IsLeast (S.ordinary p V) B := by
  have hs := stable_top e
  let P := fun W : Submodule ℝ E => V ≤ W ∧ S.stable p W
  have sub (U W) (i : P U) (j : P W) : P (U ⊓ W) ∧ P (U ⊔ W) ∧
      score p S V (U ⊓ W) + score p S V (U ⊔ W) ≤ score p S V U + score p S V W := by
    obtain ⟨r,t⟩ := stable_pair e i.2 j.2
    exact ⟨⟨le_inf i.1 j.1,r⟩,⟨i.1.trans le_sup_left,t⟩,submodular e i.2 j.2 V⟩
  obtain ⟨U,h,_,b⟩ := minimum (fun W : Submodule ℝ E => finrank ℝ W)
    (fun _ _ l => Submodule.finrank_lt_finrank_of_lt l) (score p S V) sub ⊤ ⟨le_top,hs⟩
  refine ⟨_,⟨U,h.1,h.2,rfl⟩,?_⟩
  rintro _ ⟨W,i,j,rfl⟩
  exact b W ⟨i,j⟩ le_top

def B (p : Law A) (S : Similarities A E) := sInf (S.ordinary p ⊥)

theorem ordinary (e : Ambient p S) : IsLeast (S.ordinary p ⊥) (B p S) := by
  obtain ⟨_,l⟩ := least e ⊥
  rw [B,l.csInf_eq]
  exact l

end Cost

end CutOverlaps.History.Junction
end

/-! A connected group allows a single constant plane for every
compatible quotient, so the two sets of scores coincide exactly. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E]
    {S : Similarities A E}

omit [Nonempty A] in
theorem as_fixed (e : Ambient p S) (P : Family p S.Y S.f) (hs : s ∈ p.active)
    (i : ∀ a, direction (S.f a) (P.val s) = P.val s) : intersection p i = P :=
  evaluate_injective hs (Subtype.ext (e.fixed i hs))

omit [Nonempty A] in
theorem fixed_order (e : Ambient p S) (hs : s ∈ p.active)
    (i : ∀ a, direction (S.f a) V = V) (j : ∀ a, direction (S.f a) W = W) :
    intersection p i ≤ intersection p j ↔ V ≤ W := by
  have a := ((intersection p i).property.compare (intersection p j).property hs).symm
  rwa [e.fixed i hs,e.fixed j hs] at a

theorem fixed_scores (h : Full p) (fin : p.active.Finite) (e : Ambient p g.system)
    (c : IsPreconnected (rotations g)) (P : Family p g.system.Y g.system.f)
    (hs : s ∈ p.active) : g.system.scores P s = g.system.ordinary p (P.val s) := by
  ext x
  constructor
  · rintro ⟨Q,l,rfl⟩
    have i : ∀ a, direction (g.system.f a) (Q.val s) = Q.val s := constant_invariant h fin c Q hs
    refine ⟨Q.val s,(show P.val ≤ Q.val from l) s,e.stable i,?_⟩
    rw [rate_eq e i,as_fixed e Q hs i]
  rintro ⟨W,l,w,rfl⟩
  have hl := l.trans (e.fixed w.2 hs).ge
  refine ⟨intersection p w.2,(P.property.compare (intersection p w.2).property hs).mp hl,?_⟩
  rw [e.fixed w.2 hs,rate_eq e w.2]

end Cost

end CutOverlaps.History.Junction
end

/-! The ordinary formula, its quotient versions, and their fibre
dimensions under preconnectedness of the closed rotation group. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E]
    {S : Similarities A E}

structure Formula (p : Law A) (S : Similarities A E) : Prop where
  rates : ∀ V, (∀ a, direction (S.f a) V = V) →
    Tendsto (fun n : ℕ => S.entropy p V n / n) atTop (𝓝 (S.speed p V))
  equality : S.relative (S.bottom p) = B p S
  minimum : IsLeast (S.ordinary p ⊥) (B p S)
  exact : Ball.Hausdorff (S.measure p) (B p S)
  projected : ∀ (V : Submodule ℝ E) (i : ∀ a, direction (S.f a) V = V),
    let D := S.relative (intersection p i)
    IsLeast (S.ordinary p V) D ∧ Ball.Hausdorff ((S.measure p).map (proj V)) D ∧
    ∀ᵐ u ∂(S.measure p).map (proj V), Ball.Hausdorff
      (ProbabilityTheory.condDistrib id (proj V) (S.measure p) u) (B p S - D)

theorem connected (h : Full p) (a : Spans g) (fin : p.active.Finite)
    (c : IsPreconnected (rotations g)) (proof : g.system.Conclusion p) :
    Formula p g.system := by
  have e := ambient h a fin
  obtain ⟨x,hx⟩ := p.active_ae.exists
  have all (P : Family p g.system.Y g.system.f) :
      IsLeast (g.system.ordinary p (P.val (p.state x))) (g.system.relative P) := by
    rw [←fixed_scores h fin e c P hx]
    exact (proof.relative P _ hx).1
  have low : IsLeast (g.system.ordinary p ⊥) (g.system.relative (g.system.bottom p)) :=
    all (g.system.bottom p)
  have b := low.unique (ordinary e)
  refine ⟨fun _ => speed_limit e,b,ordinary e,by rw [←b]; exact proof.exact,?_⟩
  intro V i
  have r := all (intersection p i)
  rw [e.fixed i hx] at r
  rw [←b]
  exact ⟨r,proof.ambient V i⟩

end Cost

end CutOverlaps.History.Junction
end

/-! The strict part of Gibbs needed here concerns supports only.
Equality of the cross-entropy with the entropy forces the reverse
inclusion of supports, even on a countable report alphabet. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {Ω I X Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Countable I] {F : Ω → X} {G : Ω → Y}
open Report

theorem supports {R : Report Ω I} {q : I → ℝ} (nq : ∀ i, 0 ≤ q i) (sq : HasSum q 1)
    (price : FiniteCost μ R) {f : Ω → ℝ} (it : Integrable f μ)
    (eq : ∀ᵐ x ∂μ, 0 < q (R x) ∧ bits (q (R x)) = f x)
    (tie : H μ R = ∫ x, f x ∂μ) :
    ∀ i, 0 < q i → 0 < mass μ R i := by
  have fe : (fun x => bits (q (R x))) =ᵐ[μ] f := eq.mono fun _ hx => hx.2
  have sp := R.sum (g := fun i => bits (q i)) (it.congr fe.symm)
  have d := sp.add ((sq.sub (total μ R)).div_const (Real.log 2))
  have le (i : I) : mass μ R i * bits (mass μ R i) ≤
      mass μ R i * bits (q i) + (q i - mass μ R i) / Real.log 2 := by
    have pos : 0 < mass μ R i → 0 < q i := by
      intro h
      obtain ⟨x,rfl,hx⟩ := witness h eq
      exact hx.1
    simpa [bits] using gibbs_atom (nn μ R i)
      (show mass μ R i ≤ 1 from measureReal_le_one) (nq i) pos
  intro i pi
  by_contra! bad
  have z := le_antisymm bad (nn μ R i)
  have strict : mass μ R i * bits (mass μ R i) <
      mass μ R i * bits (q i) + (q i - mass μ R i) / Real.log 2 := by
    simp only [z,zero_mul,zero_add,sub_zero]
    exact div_pos pi log_two_pos
  have h := hasSum_lt (fun i => le i) strict (R.sum (g := fun j => bits (mass μ R j)) price) d
  simp only [sub_self,zero_div,add_zero] at h
  exact tie.not_lt (h.trans_eq (integral_congr_ae fe))

end Cost

end CutOverlaps.History.Junction
end

/-! If a finer observation does not decrease the conditional
entropy of a countable report then no previously possible outcome
is ruled out on almost every refined row. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {Ω I X Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Countable I] {F : Ω → X} {G : Ω → Y}
open Report

theorem tie (K : Conditional μ F) (L : Conditional μ G) (R : Report Ω I)
    (c : FiniteCost μ R) (e : ∀ᵐ x ∂μ, ∀ᵐ y ∂K.row x, G y = G x)
    (same : K.entropy R = L.entropy R) :
    ∀ᵐ x ∂μ, ∀ i, 0 < mass (L.row x) R i → 0 < mass (K.row x) R i := by
  let a := fun x => ∫ y, K.surprise R y ∂K.row x
  let b := fun x => ∫ y, L.surprise R y ∂K.row x
  obtain ⟨_,ia,ea⟩ := kernel_mean K.invariant (K.cost R c).1
  obtain ⟨it,ib,eb⟩ := kernel_mean K.invariant (L.cost R c).1
  have rows : ∀ᵐ x ∂μ, a x ≤ b x ∧ (a x = b x →
      ∀ i, 0 < mass (L.row x) R i → 0 < mass (K.row x) R i) := by
    filter_upwards [it,K.fibre,K.row_ae (L.positive R),e] with x ix here hx ex
    have self : K.surprise R =ᵐ[K.row x] Report.info (K.row x) R := by
      filter_upwards [here] with y hy
      rw [Conditional.surprise,Conditional.probability,K.fixed hy]
      rfl
    have z : ∀ᵐ y ∂K.row x, 0 < mass (L.row x) R (R y) ∧
        bits (mass (L.row x) R (R y)) = L.surprise R y := by
      filter_upwards [hx,ex] with y hy ey
      rw [Conditional.surprise,Conditional.probability,L.fixed ey]
      rw [Conditional.probability,L.fixed ey] at hy
      exact ⟨hy,rfl⟩
    have m : a x = H (K.row x) R := integral_congr_ae self
    have p := predict (X:=R) (nn (L.row x) R) (total (L.row x) R) ix z
    exact ⟨m.trans_le p.2,fun eq => supports (nn (L.row x) R) (total (L.row x) R) p.1
      ix z (m.symm.trans eq)⟩
  have diff : 0 ≤ᵐ[μ] b - a := rows.mono fun _ h => sub_nonneg.mpr h.1
  have zero := (integral_eq_zero_iff_of_nonneg_ae diff (ib.sub ia)).mp (by
    rw [integral_sub' ib ia,ea,eb]
    exact sub_eq_zero.mpr same.symm)
  filter_upwards [rows,zero] with x hx eq
  exact hx.2 (sub_eq_zero.mp eq).symm

end Cost

end CutOverlaps.History.Junction
end

/-! Zero information forces every positive prefix after a typical
past to be realized with the same projected point. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : Similarities A E}

open MetricFactor Report

theorem no_loss (d : IntegrableWords p S) (v : S.stable p V) (zero : S.D p V = 0) :
    ∀ᵐ x ∂p.μ, ∀ᵐ y ∂p.fresh (past x), ∀ n : ℕ, ∃ z : Path A,
      chunk n z = chunk n y ∧ S.project V z = S.project V x := by
  letI := upgradeStandardBorel (Stream A)
  let K := Conditional.given p.μ (signal_m (S.project_m V))
  let L := Conditional.given p.μ (past_m (A:=A))
  have same (n : ℕ) : K.entropy (reading A n) = L.entropy (reading A n) := by
    have c := WordInfo.finite d.paid n
    have e := d.conditional_mutual v n
    rw [zero,mul_zero,mul_zero] at e
    unfold K L
    rw [Conditional.posterior_h _ _ c,Conditional.posterior_h _ _ c]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right log_two_pos.ne')).symm
  have r (n) := tie K L (reading A n) (WordInfo.finite d.paid n)
    (K.fibre.mono fun _ h => h.mono fun _ e => congrArg (@Prod.fst (Stream A) E) e) (same n)
  filter_upwards [ae_all_iff.mpr r,K.fibre] with x hx fit
  change ∀ᵐ y ∂L.row x, ∀ n : ℕ, ∃ z : Path A,
    chunk n z = chunk n y ∧ S.project V z = S.project V x
  filter_upwards [ae_all_iff.mpr fun n => live (L.row x) (reading A n)] with y hy n
  obtain ⟨z,e,f⟩ := Report.witness (hx n _ (hy n)) fit
  exact ⟨z,e,congrArg (@Prod.snd (Stream A) E) f⟩

end Cost

end CutOverlaps.History.Junction
end

/-! Point images of a common countable prefix shrink uniformly.
All cylinders meeting a fixed affine fibre force their common address
into that same fibre. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : Similarities A E}

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem same_prefix (d : IntegrableWords p S) (x : Path A) (z : ℕ → Path A)
    (agree : ∀ n, chunk n (z n) = chunk n x) :
    Tendsto (fun n => S.Y (z n)) atTop (𝓝 (S.Y x)) := by
  obtain ⟨r,pr,l,b⟩ := d.uniform
  obtain ⟨M,_,m⟩ := d.bounded
  have power (w : List A) : Trip.factor S.ρ w ≤ r^w.length := by
    induction w with
    | nil => exact (pow_zero _).symm.le
    | cons a w ih =>
      rw [List.length_cons,pow_succ']
      exact mul_le_mul (b a) ih (Trip.factor_pos S.pos _).le pr.le
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one pr.le l).mul_const (2*M)
  rw [zero_mul] at t
  refine Metric.tendsto_nhds.mpr fun ε pe => ?_
  filter_upwards [t.eventually (gt_mem_nhds pe)] with n hn
  rw [S.code.iterate (z n) n,S.code.iterate x n,agree,S.multiply]
  have f := power (chunk n x)
  rw [length_chunk] at f
  have both := (dist_le_norm_add_norm (S.Y (shift n (z n))) (S.Y (shift n x))).trans
    ((add_le_add (m _) (m _)).trans_eq (two_mul M).symm)
  exact (mul_le_mul f both dist_nonneg (pow_nonneg pr.le _)).trans_lt hn

theorem determined (d : IntegrableWords p S) (v : S.stable p V) (zero : S.D p V = 0) :
    ∀ᵐ x ∂p.μ, ∀ᵐ y ∂p.fresh (past x), S.project V y = S.project V x := by
  filter_upwards [no_loss d v zero] with x hx
  filter_upwards [hx] with y hy
  choose z good same using hy
  have lim := (proj V).continuous.continuousAt.tendsto.comp (same_prefix d y z good)
  exact tendsto_nhds_unique lim (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (same i).symm))

end Cost

end CutOverlaps.History.Junction
end

/-! The full affine hull of almost every past posterior precludes
a zero-dimensional proper quotient of a one-state system. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : Similarities A E}

theorem no_zero (d : IntegrableWords p S) (v : S.stable p V) (z : S.D p V = 0) :
    (S.carrier p).direction ≤ V := by
  have hull : ∀ᵐ x ∂p.μ, affineSpan ℝ (S.pointLaw p (past x)).support = S.carrier p :=
    ae_of_ae_map past_m.aemeasurable d.full_span
  obtain ⟨x,e,q⟩ := (hull.and (determined d v z)).exists
  let U := {y | proj V y = S.project V x}
  have c : IsClosed U := isClosed_eq (proj V).continuous continuous_const
  have ae : ∀ᵐ y ∂S.pointLaw p (past x), y ∈ U :=
    (ae_map_iff S.measurable.aemeasurable c.measurableSet).mpr q
  have sub := Measure.support_subset_of_isClosed c ae
  rw [←e,direction_affineSpan,vectorSpan_def]
  apply Submodule.span_le.mpr
  rintro _ ⟨y,iy,w,iw,rfl⟩
  exact projection_eq.mp ((show proj V y = S.project V x from sub iy).trans
    (show proj V w = S.project V x from sub iw).symm)

theorem positive (d : IntegrableWords p S) (v : S.stable p V)
    (l : V < (S.carrier p).direction) : 0 < S.D p V := by
  refine (d.nonnegative v).lt_of_ne ?_
  exact fun z => l.not_ge (no_zero d v z.symm)

theorem positive_speed (d : IntegrableWords p S) (v : S.stable p V)
    (l : V < (S.carrier p).direction) : 0 < S.speed p V :=
  (mul_pos d.positive_chi (positive d v l)).trans_le (d.entropy_bound v)

end Cost

end CutOverlaps.History.Junction
end

/-! A proper compatible kernel has strictly positive exact-map
rate in original time, by inducing on any active state. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E]
    {S : Similarities A E}

theorem nonnegative (P : Family p S.Y S.f) : 0 ≤ S.rate P := by
  refine ge_of_tendsto (free_limit P) (Eventually.of_forall fun n => ?_)
  exact div_nonneg (mul_nonneg (integral_nonneg
    (fun _ => Report.bits_nn p.μ ((S.scheme P).representative n) _)) log_two_pos.le)
    (Nat.cast_nonneg _)

theorem proper_rate (e : Ambient p S) (bd : S.bounded)
    (P : Family p S.Y S.f) (hs : s ∈ p.active) (l : P.val s ≠ ⊤) :
    0 < S.rate P := by
  letI := Trip.exists_trip hs
  have j := (S.trip_plane hs (P.val s)).mpr (evaluate s hs P).property
  have lt : P.val s < ((S.onTrips p s).carrier (Trip.induced hs)).direction := by
    rw [S.trip_carrier hs,e.each _ hs,AffineSubspace.direction_top]
    exact lt_top_iff_ne_top.mpr l
  have a := positive_speed (S.returns hs bd) j lt
  rw [S.speed_eq hs P] at a
  exact pos_of_mul_pos_left a (Trip.scale_pos hs).le

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nonempty A] in
theorem top_rate (e : Ambient p S) : S.speed p ⊤ = 0 := by
  have one (n : ℕ) (x y : Path A) : S.observable p ⊤ n x = S.observable p ⊤ n y :=
    (e.observed _ _ _ _).mpr (fun _ => Submodule.mem_top)
  have f (n : ℕ) (x : Path A) : (S.observable p ⊤ n).fibre (S.observable p ⊤ n x) = univ :=
    eq_univ_of_forall fun y => one n y x
  have a (n : ℕ) : S.entropy p ⊤ n / n = 0 := by
    simp [Similarities.entropy,Report.H,Report.info,Report.mass,f,bits]
  change limUnder atTop (fun n : ℕ => S.entropy p ⊤ n / n) = 0
  simp_rw [a]
  exact tendsto_const_nhds.limUnder_eq

end Cost

end CutOverlaps.History.Junction
end

/-! The constant-family comparison and the ambient cap for the
ordinary score. Logarithms in both rate terms use natural units. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E]
    {S : Similarities A E}

def actual (p : Law A) (S : Similarities A E) := S.relative (S.bottom p)

theorem to_constant (e : Ambient p S) (proof : S.Conclusion p) :
    actual p S ≤ B p S := by
  obtain ⟨x,hx⟩ := p.active_ae.exists
  obtain ⟨V,_,v,b⟩ := (ordinary e).1
  apply (proof.least _ hx).2
  refine ⟨intersection p v.2,?_⟩
  rw [e.fixed v.2 hx,←rate_eq e v.2]
  simpa [dimension] using b

theorem upper (e : Ambient p S) (v : S.stable p V) :
    B p S ≤ dimension V + S.speed p V / Trip.chi p S.ρ := by
  refine (ordinary e).2 ⟨V,bot_le,v,?_⟩
  simp [dimension]

theorem capped (e : Ambient p S) : B p S ≤ finrank ℝ E := by
  have b := upper e (stable_top e)
  simpa [top_rate e,dimension] using b

theorem sum_bound (h : Full p) (fin : p.active.Finite) (e : Ambient p S)
    (P : Family p S.Y S.f) :
    B p S ≤ dimension (join P) + S.speed p (join P) / Trip.chi p S.ρ ∧
    S.speed p (join P) ≤ S.rate P := by
  have v := e.stable (join_stable h fin P)
  exact ⟨upper e v,price_le e P (fun _ hs => le_sSup (mem_image_of_mem P.val hs)) v.2⟩

theorem comparison (h : Full p) (fin : p.active.Finite) (e : Ambient p S)
    (P : Family p S.Y S.f) (hs : s ∈ p.active) :
    B p S ≤ p.active.ncard * dimension (P.val s) + S.rate P / Trip.chi p S.ρ := by
  obtain ⟨cost,rate⟩ := sum_bound h fin e P
  refine cost.trans (add_le_add ?_ (div_le_div_of_nonneg_right rate (Trip.chi_pos p S.pos S.small).le))
  unfold dimension
  exact_mod_cast (join_rank fin P hs).trans (Nat.mul_le_mul_right _ (ncard_image_le fin))

end Cost

end CutOverlaps.History.Junction
end

/-! The minimizer has rank strictly below the point dimension
unless the point already has full dimension. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E]
    {S : Similarities A E}

theorem rank_below (e : Ambient p S) (bd : S.bounded) (P : Family p S.Y S.f)
    (hs : s ∈ p.active) (minimizes : dimension (P.val s) + S.rate P / Trip.chi p S.ρ = actual p S)
    (l : actual p S < finrank ℝ E) :
    dimension (P.val s) < actual p S := by
  have c := Trip.chi_pos p S.pos S.small
  have no : P.val s ≠ ⊤ := by
    intro t
    have b := (le_add_of_nonneg_right (div_nonneg (nonnegative P) c.le)).trans_eq minimizes
    rw [t] at b
    exact l.not_ge (by simpa [dimension] using b)
  exact (lt_add_of_pos_right _ (div_pos (proper_rate e bd P hs no) c)).trans_eq minimizes

theorem integer (h : Full p) (fin : p.active.Finite) (e : Ambient p S)
    (bd : S.bounded) (proof : S.Conclusion p) (l : actual p S < finrank ℝ E) :
    ∃ k : ℕ, (k : ℝ) < actual p S ∧
      B p S ≤ actual p S + ((p.active.ncard:ℝ)-1) * k := by
  obtain ⟨x,hx⟩ := p.active_ae.exists
  obtain ⟨P,m⟩ := (proof.least _ hx).1
  refine ⟨_,rank_below e bd P hx m l,?_⟩
  have c := comparison h fin e P hx
  change _ + _ = actual p S at m
  unfold dimension at c m
  linarith only [c,m]

end Cost

end CutOverlaps.History.Junction
end

/-! Integer squeezing. The strict inequality between the kernel
rank and point dimension is responsible for the ceiling. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

namespace Cost
open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

def ceiling (d m : ℕ) := ⌈(d:ℝ) / m⌉₊

theorem ceiling_le (d : ℕ) (hm : 0 < m) : ceiling d m ≤ d := by
  apply Nat.ceil_le.mpr
  exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hm)

theorem ceiling_lt {d : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) : ceiling d m < d := by
  suffices ceiling d m ≤ d-1 by omega
  apply Nat.ceil_le.mpr
  rw [div_le_iff₀ (by positivity : 0 < (m:ℝ))]
  exact_mod_cast (show d ≤ (d-1)*m from
    (show d ≤ (d-1)*2 by omega).trans (Nat.mul_le_mul_left _ hm))

theorem squeezed {d : ℕ} {X : ℝ} (hm : 0 < m)
    (b : (d:ℝ) ≤ X + ((m:ℝ)-1)*k) (l : (k:ℝ) < X)
    (u : X ≤ ceiling d m) :
    X = ceiling d m ∧ (2 ≤ m → k + 1 = ceiling d m ∧ d = m*k + 1) := by
  let c := ceiling d m
  have p : 0 < (m:ℝ) := by exact_mod_cast hm
  have j : (c:ℝ) < (d:ℝ)/m + 1 := Nat.ceil_lt_add_one (by positivity)
  have f : c*m + 1 ≤ d+m := by
    apply Nat.succ_le_of_lt
    have a := (sub_lt_iff_lt_add.mpr j : (c:ℝ)-1 < d/(m:ℝ))
    have r := (lt_div_iff₀ p).mp a
    exact_mod_cast (show (c:ℝ)*m < d+(m:ℝ) by linarith only [r])
  have f' : (c:ℝ)*m + 1 ≤ d+(m:ℝ) := by exact_mod_cast f
  have kl : k+1 ≤ c := Nat.succ_le_of_lt (Nat.cast_lt.mp (l.trans_le u))
  have k' : (k:ℝ)+1 ≤ c := by exact_mod_cast kl
  have m' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have le := mul_le_mul_of_nonneg_left k' (sub_nonneg.mpr m')
  change X ≤ c at u
  have eq : X = c := le_antisymm u (by linarith only [le,b,f'])
  refine ⟨eq,fun large => ?_⟩
  have id : k+1 = c := by
    refine kl.eq_or_lt.resolve_right fun strict => ?_
    have a : (1:ℝ) < m := by exact_mod_cast large
    have z : (k:ℝ)+1 < c := by exact_mod_cast strict
    linarith only [mul_lt_mul_of_pos_left z (sub_pos.mpr a),f',b,eq]
  have id' : (k:ℝ)+1 = c := by exact_mod_cast id
  rw [←id'] at eq f'
  exact ⟨id,by exact_mod_cast (show (d:ℝ) = m*(k:ℝ)+1 by linarith only [eq,f',b])⟩

end Cost

end CutOverlaps.History.Junction
end
