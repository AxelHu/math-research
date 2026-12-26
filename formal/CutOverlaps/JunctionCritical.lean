import CutOverlaps.JunctionMinimum
import CutOverlaps.JunctionSeparation
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! Resample both tracks on the same finite set of distinct sites. The hidden chain and cyclic packets remain fixed. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction Ink
variable {t : Tree} {n b : ℕ} {Φ : ℝ → ℝ}

attribute [local instance] Digit.flat_prob
namespace Ink
variable {r : ℕ → ℕ} {l : ℕ} [NeZero b]

abbrev RankPair (b l : ℕ) := Fin (b^l) × Fin (b^l)

abbrev flatPair (b l : ℕ) [NeZero b] : Measure (RankPair b l) :=
  (Digit.flat (b^l)).prod (Digit.flat (b^l))

theorem flat_pair (i : RankPair b l) :
    (flatPair b l).real {i} = (Fintype.card (RankPair b l):ℝ)⁻¹ := by
  rw [show ({i} : Set (RankPair b l)) = {i.1} ×ˢ {i.2} by simp,measureReal_def,
    flatPair,Measure.prod_prod,Digit.single,Digit.single]
  simp [RankPair,ENNReal.toReal_mul]

omit [NeZero b] in
theorem rank_size : Real.log (Fintype.card (RankPair b l)) = l * Real.log (b*b:ℕ) := by
  unfold RankPair
  rw [Fintype.card_prod,Fintype.card_fin,←mul_pow,Nat.cast_pow,Real.log_pow]

def replace (q : Fin l → ℤ) (z : Noise r b) (a : RankPair b l) : Noise r b :=
  ((Ribbon.write q z.1.1 a.1,Ribbon.write q z.1.2 a.2),z.2)

theorem refresh (q : Fin l → ℤ) (hq : Function.Injective q) :
    MeasurePreserving (fun u : Noise r b × RankPair b l => replace q u.1 u.2)
      ((law r b).prod (flatPair b l)) (law r b) := by
  let ν := Digit.flat (b^l)
  have a := Refresh.left (Refresh.left (Ribbon.refresh (b := b) _ hq) (Ribbon.iid b))
    (Line.independent (seed r b))
  have k := Refresh.left (Refresh.right (Ribbon.refresh (b := b) _ hq) (Ribbon.iid b))
    (Line.independent (seed r b))
  exact k.comp ((a.prod (MeasurePreserving.id ν)).comp
    ((measurePreserving_prodAssoc (law r b) ν ν).symm MeasurableEquiv.prodAssoc))

end Ink

end CutOverlaps.History.Tail
end

/-! For a fixed hidden path, enumerate the eligible sites of the observed block. The expected number has a lower bound linear in the length, with no independence assumption on the hidden chain. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction Ink
variable {t : Tree} {n b : ℕ} {Φ : ℝ → ℝ}

namespace Tree
variable (t : Tree) (n m : ℕ) (x : Path ℕ)

def selected := Finset.univ.filter (fun i : Fin m => x ∈ t.safe n i.val)
abbrev count := (t.selected n m x).card

def position (i : Fin (t.count n m x)) : Fin m :=
  ((t.selected n m x).equivFin.symm i).val

def place (i : Fin (t.count n m x)) : ℤ := (t.position n m x i).val

theorem chosen (i : Fin (t.count n m x)) : x ∈ t.safe n (t.place n m x i) :=
  (Finset.mem_filter.mp ((t.selected n m x).equivFin.symm i).property).2

theorem distinct : Function.Injective (t.place n m x) := by
  intro i j h
  apply (t.selected n m x).equivFin.symm.injective
  exact Subtype.ext (Fin.ext (Int.ofNat_inj.mp h))

theorem sum_indicators :
    (t.count n m x:ℝ) = ∑ i : Fin m, (t.safe n i.val).indicator (fun _ => (1:ℝ)) x := by
  simp only [count,selected,Finset.natCast_card_filter,Set.indicator]

end Tree

namespace Weights
variable (w : Weights t n b Φ) (m : ℕ)

theorem sites_integrable :
    Integrable (fun x => (t.count n m x : ℝ)) w.chain.law := by
  simp only [Tree.sum_indicators]
  exact integrable_finset_sum _ (fun i _ => (integrable_const _).indicator (t.safe_m _ _))

theorem sites_lower :
    m * w.density ≤ ∫ x, (t.count n m x:ℝ) ∂w.chain.law := by
  simp only [Tree.sum_indicators]
  rw [integral_finset_sum _ (fun i _ => (integrable_const _).indicator (t.safe_m _ _))]
  have u := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) =>
    w.fraction i.val)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at u
  refine u.trans_eq (Finset.sum_congr rfl (fun i _ => ?_))
  rw [integral_indicator (t.safe_m _ _),setIntegral_const,smul_eq_mul,mul_one]

end Weights

end CutOverlaps.History.Tail
end

/-! Resampling eligible sites cannot affect a cyclic packet, a leg, or any other visible site. The pair of replacement strings can be read back at the eligible sites. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction Ink
variable {t : Tree} {n b : ℕ} {Φ : ℝ → ℝ}

attribute [local instance] Digit.flat_prob
namespace Tree
variable {x : Path ℕ} {l : ℕ} {q : Fin l → ℤ} (z : t.Field n b)
    (h : ∀ i, x ∈ t.safe n (q i))

include h

theorem packet_same {p : Spot} (hp : p ∈ t.peaks n x) (a : RankPair b l) :
    color p (Ink.replace q z a) = color p z := by
  have e (i : Fin (t.radius n p.2)) : sitesA (t.radius n) p i ∉ range q := by
    rintro ⟨j,hj⟩
    exact blockedA hp i (hj ▸ h j)
  have g : Ribbon.write q z.1.1 a.1 ∘ sitesA (t.radius n) p =
      z.1.1 ∘ sitesA (t.radius n) p :=
    funext fun i => Ribbon.write_out _ _ _ (e i)
  unfold color readA Ribbon.read
  simp only [Ink.replace,g]

theorem same {k : ℤ} (hk : k ∉ range q) (a : RankPair b l) :
    let v := paint (t.peaks n x) (Ink.replace q z a)
    let u := paint (t.peaks n x) z
    (v.1 k,v.2 k) = (u.1 k,u.2 k) := by
  dsimp only
  refine Prod.ext (Ribbon.write_out _ _ _ hk) ?_
  by_cases r : ∃ u, active (t.radius n) (t.peaks n x) k u
  · simp only [paint,dif_pos r,atIndex,packet_same z h r.choose_spec.1]
  simp only [paint,dif_neg r,Ink.replace,Ribbon.write_out _ _ _ hk]

theorem changed (hq : Function.Injective q) (a : RankPair b l) (i : Fin l) :
    let v := paint (t.peaks n x) (Ink.replace q z a)
    (v.1 (q i),v.2 (q i)) = ((Ribbon.code b l).symm a.1 i,(Ribbon.code b l).symm a.2 i) := by
  have r : ¬∃ u, active (t.radius n) (t.peaks n x) (q i) u := by
    rintro ⟨⟨p,j⟩,hp,e⟩
    exact blockedB hp j (e.symm ▸ h i)
  simp only [paint,dif_neg r,Ink.replace,Ribbon.write_in _ hq]

end Tree

end CutOverlaps.History.Tail
end

/-! The actual ordinary quotient at the zero kernel reads the pair of fresh strings, for every legal hidden trajectory and every choice of the other noise. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction Tree Ink Rotations Module
attribute [local instance] Digit.flat_prob
namespace Example
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : ℕ}

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NeZero b]
  {n : ℕ} {Φ : ℝ → ℝ} {s : Frame A E}
  (w : Weights s.toGenerators.tree n b Φ)

variable (m : ℕ)

abbrev report := (maps s b).observable (source w) ⊥ m

abbrev observed (x : Path ℕ) (z : s.toGenerators.tree.Field n b) :=
  s.toGenerators.tree.output n s.toGenerators.encoding.label (x,z)

theorem inject (x : Path ℕ) (h : ∀ k, s.toGenerators.tree.edge (x k) (x (k+1)))
    (z : s.toGenerators.tree.Field n b) :
    Function.Injective (fun a => report w m (observed (s := s) x
      (Ink.replace (s.toGenerators.tree.place n m x) z a))) := by
  let q := s.toGenerators.tree.place n m x
  have good := s.toGenerators.tree.chosen n m x
  have hq := s.toGenerators.tree.distinct n m x
  let T := fun a => paint (s.toGenerators.tree.peaks n x) (Ink.replace q z a)
  intro a c e
  have l := ((maps s b).observe_eq (source w) ⊥ m _ _).mp e 0
    (by rw [carrier]; exact AffineSubspace.mem_top _ _ _)
  rw [Submodule.mem_bot,sub_eq_zero] at l
  have fixed (i : Fin m) (hi : x i.val ≠ 0) :
      ((T a).1 i.val,(T a).2 i.val) = ((T c).1 i.val,(T c).2 i.val) := by
    have out : (i.val:ℤ) ∉ range q := by
      rintro ⟨j,r⟩
      exact hi (r ▸ (good j).1)
    exact (Tree.same z good out a).trans (Tree.same z good out c).symm
  have v := recover s x (T a) m (T c) h fixed l
  have g (j : Fin (s.toGenerators.tree.count n m x)) :=
    (Tree.changed z good hq a j).symm.trans
      ((v (s.toGenerators.tree.position n m x j)).trans (Tree.changed z good hq c j))
  exact Prod.ext ((Ribbon.code b _).symm.injective (funext fun j => (Prod.mk.inj (g j)).1))
    ((Ribbon.code b _).symm.injective (funext fun j => (Prod.mk.inj (g j)).2))

end Example

end CutOverlaps.History.Tail
end

/-! Integrating the conditional resampling inequality gives a finite-length lower bound on the true ordinary entropy. The original likelihood, and no entropy of an auxiliary conditioning variable, appears in the integral. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction Tree Ink Rotations Module
attribute [local instance] Digit.flat_prob
namespace Example
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : ℕ}

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NeZero b]
  {n : ℕ} {Φ : ℝ → ℝ} {s : Frame A E}
  (w : Weights s.toGenerators.tree n b Φ)

variable (m : ℕ)

theorem average :
    (∫ x, (s.toGenerators.tree.count n m x:ℝ) * Real.log (b*b:ℕ) / Real.log 2 ∂w.chain.law)
      ≤ Report.H (source w).μ (report w m) := by
  let R := report w m
  let L := Report.info (source w).μ R
  let t := s.toGenerators.tree
  let U := t.output (b := b) n s.toGenerators.encoding.label
  have paid : Integrable L (source w).μ := Peel.paid _ _ _ _
  have carried : MeasurePreserving U (w.chain.law.prod (Ink.law (t.radius n) b)) (source w).μ :=
    w.true_output s.toGenerators.encoding
  have it : Integrable (fun z => L (U z)) (w.chain.law.prod (Ink.law (t.radius n) b)) :=
    carried.integrable_comp_of_integrable paid
  have eq : (∫ z, L (U z) ∂w.chain.law.prod (Ink.law (t.radius n) b)) =
      Report.H (source w).μ R := by
    have known : AEStronglyMeasurable L ((w.chain.law.prod (Ink.law (t.radius n) b)).map U) :=
      (Report.info_m (source w).μ R).aestronglyMeasurable
    rw [←integral_map carried.measurable.aemeasurable known,carried.map_eq]
    rfl
  rw [integral_prod _ it] at eq
  refine le_trans ?_ eq.le
  have live := Measure.ae_ae_of_ae_prod (carried.quasiMeasurePreserving.ae
    (Report.live (source w).μ R))
  refine integral_mono_ae (((w.sites_integrable m).mul_const _).div_const _) it.integral_prod_left ?_
  filter_upwards [live,it.prod_right_ae,w.chain.legal] with x hx ix legal
  have ok : ∀ k, t.edge (x k) (x (k+1)) := fun k => (w.jump_edge _ _).mp (legal k)
  have h := Peel.resample (μ := (source w).μ) (R := R) (fun z => U (x,z)) flat_pair
    (Ink.refresh _ (t.distinct n m x)) ix hx
    (Eventually.of_forall (inject w m x ok))
  rw [Ink.rank_size] at h
  exact h

def gain := w.density * Real.log (b*b:ℕ)

theorem finite_lower :
    gain w * m ≤ (maps s b).entropy (source w) ⊥ m := by
  have h := average w m
  rw [integral_div,integral_mul_const,div_le_iff₀ log_two_pos] at h
  have hp : 0 ≤ Real.log (b*b:ℕ) := Real.log_nonneg (by
    exact_mod_cast Nat.mul_pos (NeZero.pos b) (NeZero.pos b))
  apply le_trans _ h
  rw [gain,mul_comm _ (m:ℝ),←mul_assoc]
  exact mul_le_mul_of_nonneg_right (w.sites_lower m) hp

theorem ordinary_lower : gain w ≤ (maps s b).speed (source w) ⊥ := by
  refine Peel.lower (carrier w) ⟨bot_le,fun a => ?_⟩ (fun m _ => finite_lower w m)
  change (⊥ : Submodule ℝ E).map ((maps s b).f a).linear.toLinearMap = _
  exact Submodule.map_bot _

end Example

end CutOverlaps.History.Tail
end

/-! The ordinary minimum in the full-dimensional examples. The common bottom rate actually equals the ordinary zero-kernel speed. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction Tree Ink Rotations Module
attribute [local instance] Digit.flat_prob
namespace Example
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : ℕ}

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NeZero b]
  {n : ℕ} {Φ : ℝ → ℝ} {s : Frame A E}
  (w : Weights s.toGenerators.tree n b Φ)

open Similarities

theorem ambient : Cost.Ambient (source w) (maps s b) :=
  ⟨carrier w,fun _ hk => full_room w hk⟩

theorem clock : Trip.chi (source w) (maps s b).ρ = exponent b := by
  change (∫ _ : Path (SymbolPair A b), exponent b ∂(source w).μ) = exponent b
  simp

theorem bottom : (maps s b).rate ((maps s b).bottom (source w)) =
    (maps s b).speed (source w) ⊥ := by
  have h := Cost.stable_bot (ambient w)
  rw [Cost.rate_eq (ambient w) h.2]
  apply congrArg
  apply (evaluate_injective ((names w).live 0))
  exact Subtype.ext ((ambient w).fixed h.2 ((names w).live 0)).symm

theorem top_price : (maps s b).speed (source w) ⊤ = 0 := by
  let S := maps s b
  let p := source w
  have e (k : ℕ) (x : Path (SymbolPair A b)) :
      (S.observable p ⊤ k).fibre (S.observable p ⊤ k x) = univ :=
    eq_univ_of_forall fun y => (S.observe_eq p ⊤ k y x).mpr (fun _ _ => Submodule.mem_top)
  have a (k : ℕ) : S.entropy p ⊤ k / k = 0 := by
    simp [Similarities.entropy,Report.H,Report.info,Report.mass,e,bits]
  change limUnder atTop (fun k : ℕ => S.entropy p ⊤ k / k) = 0
  simp_rw [a]
  exact tendsto_const_nhds.limUnder_eq

theorem least (h : (finrank ℝ E:ℝ) * exponent b ≤ gain w) :
    IsLeast ((maps s b).ordinary (source w) ⊥) (finrank ℝ E:ℝ) := by
  refine ⟨⟨⊤,le_top,Cost.stable_top (ambient w),?_⟩,?_⟩
  · simp [dimension,top_price]
  rintro _ ⟨T,_,ht,rfl⟩
  rcases rigid w ht with rfl | rfl
  · simp only [sub_self,zero_add,clock]
    exact (le_div_iff₀ exponent_pos).mpr (h.trans (ordinary_lower w))
  simp [dimension,top_price]

theorem B (h : (finrank ℝ E:ℝ) * exponent b ≤ gain w) :
    Cost.B (source w) (maps s b) = finrank ℝ E := (least w h).csInf_eq

end Example

end CutOverlaps.History.Tail
end

/-! Verification of the raw finite-system hypotheses: distinct maps, full cylinders, a full affine span, and exactly the full orientation-preserving rotation group. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction Tree Ink Rotations Module
attribute [local instance] Digit.flat_prob
namespace Example
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : ℕ}

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NeZero b]
  {n : ℕ} {Φ : ℝ → ℝ} {s : Frame A E}
  (w : Weights s.toGenerators.tree n b Φ)

open Similarities

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem distinct (s : Frame A E) : Function.Injective (system s b).f := by
  intro a c eq
  have h (x : E) := congrArg (fun f : E ≃ᵃ[ℝ] E => f x) eq
  simp only [SimInput.act] at h
  have u := h 0
  simp only [map_zero,smul_zero,add_zero] at u
  have g : s.step a.1 = s.step c.1 := by
    ext x
    have k := h x
    rw [u] at k
    exact smul_right_injective E ratio_pos.ne' (add_left_cancel k)
  have axis_ne : s.axis ≠ 0 := fun hb => by
    have p := s.unit
    rw [hb,norm_zero] at p
    exact zero_ne_one p
  have e := smul_left_injective ℝ axis_ne (show ((digit a.2:ℝ) / base b) • s.axis =
    ((digit c.2:ℝ) / base b) • s.axis from u)
  rw [div_left_inj' (show (base b:ℝ) ≠ 0 by exact_mod_cast (base_pos b).ne')] at e
  exact Prod.ext (s.injective g) (digit_injective (Nat.cast_injective e))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem rotations (s : Frame A E) : Cost.rotations (system s b) = special E :=
  closed_group s

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem full : Cost.Full (source w) := by
  intro u
  let a := fun k : ℕ => if h : k < u.length then u.get ⟨k,h⟩ else Classical.arbitrary _
  have pos := w.full_observation s.toGenerators.encoding a u.length
  refine pos_iff_ne_zero.mp (pos.trans_le (measure_mono ?_))
  intro x hx
  change chunk u.length x = u
  refine Eq.trans ?_ (List.ofFn_get u)
  refine congrArg List.ofFn (funext fun i => ?_)
  have h := hx i.val i.isLt
  rw [Junction.future_at] at h
  exact h.trans (dif_pos i.isLt)

include w in
theorem spans : Cost.Spans (system s b) := by
  let L := affineSpan ℝ (range (maps s b).Y)
  have h : (source w).room (maps s b).Y (root w) ≤ L :=
    (source w).room_le (maps s b).measurable
      (Eventually.of_forall fun x _ => subset_affineSpan ℝ _ (mem_range_self x))
  rw [full_room w ((names w).live 0)] at h
  exact top_unique h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem infinite : (source w).active.Infinite := by
  intro bad
  have h := bad.preimage ((names w).injective.injOn (s := (names w).idx ⁻¹' (source w).active))
  exact infinite_univ (h.subset (fun i _ => (names w).live i))

end Example

end CutOverlaps.History.Tail
end

/-! Bounds for the actual common-state infimum. A zero-dimensional candidate at one active state is the bottom family at every state. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction Tree Ink Rotations Module
attribute [local instance] Digit.flat_prob
namespace Example
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : ℕ}

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NeZero b]
  {n : ℕ} {Φ : ℝ → ℝ} {s : Frame A E}
  (w : Weights s.toGenerators.tree n b Φ)

open Similarities

def value := (maps s b).relative ((maps s b).bottom (source w))

theorem candidates {k : ℕ} (hk : k ∈ (source w).active) :
    value w = sInf ((maps s b).candidates (source w) k) := by
  rw [value,relative,(maps s b).common_scores _
    (Classical.choose_spec (source w).active_ae.exists) hk,all_scores]

theorem nonnegative (V : Family (source w) (maps s b).Y (maps s b).f) :
    0 ≤ (maps s b).rate V := by
  refine ge_of_tendsto (Cost.free_limit V) (Eventually.of_forall fun m => ?_)
  exact div_nonneg (mul_nonneg (integral_nonneg (fun _ => Report.bits_nn _ _ _))
    log_two_pos.le) (Nat.cast_nonneg _)

theorem lower (h : exponent b ≤ gain w) :
    1 ∈ lowerBounds ((maps s b).candidates (source w) (root w)) := by
  rintro _ ⟨V,rfl⟩
  by_cases a : V.val (root w) = ⊥
  · have q : V = (maps s b).bottom (source w) :=
      evaluate_injective ((names w).live 0) (Subtype.ext a)
    rw [a,q,bottom,clock]
    simp only [dimension,finrank_bot,Nat.cast_zero,zero_add]
    exact (one_le_div exponent_pos).mpr (h.trans (ordinary_lower w))
  have v : (1:ℝ) ≤ dimension (V.val (root w)) := by
    unfold dimension
    exact_mod_cast Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp a)
  exact v.trans (le_add_of_nonneg_right
    (div_nonneg (nonnegative w _) (Trip.chi_pos _ (maps s b).pos (maps s b).small).le))

theorem bounds (h : exponent b ≤ gain w) :
    1 ≤ value w ∧ value w ≤ 1 + (maps s b).rate (line w) / exponent b := by
  have live : root w ∈ (source w).active := (names w).live 0
  have mem : 1 + (maps s b).rate (line w) / exponent b ∈
      (maps s b).candidates (source w) (root w) :=
    ⟨line w,by rw [clock,squareCost w live]⟩
  rw [candidates w live]
  exact ⟨le_csInf ⟨_,mem⟩ (lower w h),csInf_le ⟨1,lower w h⟩ mem⟩

end Example

end CutOverlaps.History.Tail
end

/-! On one root-to-root transition the entire map modulo the moving line is fixed. This gives a high-mass atom in the actual one-step representative law, with no state entropy charge. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction Tree Ink Rotations Module
attribute [local instance] Digit.flat_prob
namespace Example
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : ℕ}

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NeZero b]
  {n : ℕ} {Φ : ℝ → ℝ} {s : Frame A E}
  (w : Weights s.toGenerators.tree n b Φ)

abbrev scheme := (maps s b).scheme (line w)
abbrev record := (scheme w).representative 1
def common (a : A) := (scheme w).choose (I := Word (SymbolPair A b) 1) List.ofFn
  (root w) (root w) (fun _ => (a,0,0))

theorem same_record {a : A} (ha : s.step a = 1) {x : Path (SymbolPair A b)}
    (h : (source w).state x = root w) (k : (source w).state (shift 1 x) = root w)
    (e : (source w).edge ((source w).state x) (x 0) ((source w).state (shift 1 x))) :
    record w x = common w a := by
  rw [h,k] at e
  have l : s.step (x 0).1 = s.toGenerators.state 0 * (s.toGenerators.state 0)⁻¹ :=
    (names w).label e
  rw [mul_inv_cancel] at l
  change (scheme w).choose List.ofFn ((source w).state x) ((source w).state (shift 1 x))
    (block 0 1 x) = _
  rw [h,k,common,(scheme w).choose_eq,Scheme.letters,chunk_one]
  apply (scheme w).same_iff.mpr
  intro z _
  rw [List.ofFn_succ,List.ofFn_zero]
  change (((digit (x 0).2:ℝ) / base b) • s.axis + ratio b • s.step (x 0).1 z) -
      (((digit ((0,0) : Fin b × Fin b):ℝ) / base b) • s.axis + ratio b • s.step a z) ∈
    (line w).val (root w)
  rw [l,ha,add_sub_add_right_eq_sub,←sub_smul,root_line]
  exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩

theorem common_mass {a : A} (ha : s.step a = 1) :
    2 * w.π 0 - 1 ≤ Report.mass (source w).μ (record w) (common w a) := by
  let p := source w
  let B := p.cell (root w)
  let C := shift 1 ⁻¹' B
  have mb : MeasurableSet B := p.cell_m _
  have mc : MeasurableSet C := measurable_shift _ mb
  have bmass : p.μ.real B = w.π 0 := by
    exact (congrArg ENNReal.toReal ((names w).mass 0)).trans (ENNReal.toReal_ofReal (w.pos 0).le)
  have cmass : p.μ.real C = w.π 0 := by
    exact (congrArg ENNReal.toReal ((p.moves 1).measure_preimage mb.nullMeasurableSet)).trans bmass
  have a₁ := measureReal_union_add_inter (s := B) (μ := p.μ) mc
  have a₂ : p.μ.real (B ∪ C) ≤ 1 := measureReal_le_one
  have l : 2 * w.π 0 - 1 ≤ p.μ.real (B ∩ C) := by
    linarith only [a₁,a₂,bmass,cmass]
  apply l.trans
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [p.edge_ae] with x e hx
  exact same_record w ha hx.1 hx.2 e

end Example

end CutOverlaps.History.Tail
end

/-! The fixed-alphabet one-step entropy tends to zero. The ordinary zero-kernel price tends from below to at least the entire two-track capacity. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction Tree Ink Rotations Module
attribute [local instance] Digit.flat_prob
namespace Example
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : ℕ}

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NeZero b]
  {Φ : ℝ → ℝ} {s : Frame A E}
  (w : ∀ n, Weights s.toGenerators.tree n b Φ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace A] [MeasurableSingletonClass A] [NeZero b] in
theorem pi_limit : Tendsto (fun n => (w n).π 0) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub scale_zero
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun n => (sub_le_sub_left (w n).small 1).trans (w n).choice.root_lower)
    (fun n => (w n).prob _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace A] [MeasurableSingletonClass A] [NeZero b] in
theorem duration_zero : Tendsto (fun n => (w n).duration) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds scale_zero
    (fun n => tsum_nonneg (fun _ => mul_nonneg (Nat.cast_nonneg _) ((w n).pos _).le))
    (fun n => (w n).choice.duration.2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace A] [MeasurableSingletonClass A] [NeZero b] in
theorem gain_limit : Tendsto (fun n => gain (w n)) atTop (𝓝 (Real.log (b*b:ℕ))) := by
  have h := ((pi_limit w).sub ((duration_zero w).const_mul 2)).mul_const (Real.log (b*b:ℕ))
  rw [mul_zero,sub_zero,one_mul] at h
  exact h

theorem rate_zero :
    Tendsto (fun n => (maps s b).rate (line (w n))) atTop (𝓝 0) := by
  obtain ⟨a,ha⟩ := s.idle
  have l := ((pi_limit w).const_mul 2).sub_const 1
  rw [mul_one,show (2:ℝ) - 1 = 1 by norm_num] at l
  have u : Tendsto (fun n => Report.mass (source (w n)).μ (record (w n)) (common (w n) a))
      atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds
      (fun n => common_mass (w n) ha) (fun _ => measureReal_le_one)
  have t := Peel.calm (fun n => (source (w n)).μ) (fun n => record (w n))
    (fun n => common (w n) a) u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun n => nonnegative _ _) (fun n => ?_)
  apply mul_le_mul_of_nonneg_right _ log_two_pos.le
  have h := (scheme (w n)).at_most (Nat.one_pos)
  rw [Nat.cast_one,div_one] at h
  exact h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem prices (h : (finrank ℝ E:ℝ) * exponent b < Real.log b) :
    ∀ᶠ n in atTop, (finrank ℝ E:ℝ) * exponent b ≤ gain (w n) := by
  have k : (finrank ℝ E:ℝ) * exponent b < Real.log (b*b:ℕ) :=
    h.trans_le (Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos b)) (by
      exact_mod_cast Nat.le_mul_of_pos_right b (NeZero.pos b)))
  exact (gain_limit w).eventually (le_mem_nhds k)

theorem value_limit (hd : 2 ≤ finrank ℝ E)
    (h : (finrank ℝ E:ℝ) * exponent b < Real.log b) :
    Tendsto (fun n => value (w n)) atTop (𝓝 1) := by
  have u := ((rate_zero w).div_const (exponent b)).const_add 1
  rw [zero_div,add_zero] at u
  have lower : (1:ℝ) ≤ finrank ℝ E := by
    exact_mod_cast (show 1 ≤ finrank ℝ E by omega)
  have first := le_mul_of_one_le_left (exponent_pos (b := b)).le lower
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    ((prices w h).mono fun n hn => (bounds (w n) (first.trans hn)).1)
    ((prices w h).mono fun n hn => (bounds (w n) (first.trans hn)).2)

end Example

end CutOverlaps.History.Tail
end

/-! A fixed finite similarity system works for every prescribed subquadratic Young function. Each member has the sharp critical tail and full ordinary minimum, while the actual common-state value tends to one. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open MobiusOverlaps.Cuts Junction Tree Ink Rotations Module
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

structure Series (g : SimInput A E) (Φ : ℝ → ℝ) (p : ℕ → Junction.Law A) : Prop
    extends Sharp Φ p where
  full : ∀ n, Cost.Full (p n)
  ambient : ∀ n, Cost.Ambient (p n) g.system
  infinite : ∀ n, (p n).active.Infinite
  ordinary : ∀ n, Cost.B (p n) g.system = finrank ℝ E
  least : ∀ n, IsLeast (g.system.ordinary (p n) ⊥) (finrank ℝ E:ℝ)
  bottom : ∀ n, g.system.rate (g.system.bottom (p n)) = g.system.speed (p n) ⊥
  lower : ∀ n, 1 ≤ g.system.relative (g.system.bottom (p n))
  limit : Tendsto (fun n => g.system.relative (g.system.bottom (p n))) atTop (𝓝 1)

namespace Example

theorem series {b : ℕ} [NeZero b] (s : Frame A E)
    (hd : 2 ≤ finrank ℝ E) (hb : 1 < b)
    (l : (finrank ℝ E:ℝ) * exponent b < Real.log b) {Φ : ℝ → ℝ} (h : Young Φ) :
    ∃ p, Series (system s b) Φ p := by
  let w := fun n => (s.toGenerators.tree.weights n hb h).some
  obtain ⟨k,hk⟩ := eventually_atTop.1 (prices w l)
  let e := fun n => k + n
  have t : Tendsto e atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_left n k) tendsto_id
  have cap n := hk (e n) (Nat.le_add_right _ _)
  have lower : (1:ℝ) ≤ finrank ℝ E := by
    exact_mod_cast (show 1 ≤ finrank ℝ E by omega)
  have first := le_mul_of_one_le_left (exponent_pos (b := b)).le lower
  exact ⟨fun n => source (w (e n)),{
    toSharp := (s.toGenerators.sharp h w).reindex t
    full := fun n => full (w (e n))
    ambient := fun n => ambient (w (e n))
    infinite := fun n => infinite (w (e n))
    ordinary := fun n => B (w (e n)) (cap n)
    least := fun n => least (w (e n)) (cap n)
    bottom := fun n => bottom (w (e n))
    lower := fun n => (bounds (w (e n)) (first.trans (cap n))).1
    limit := (value_limit w hd l).comp t
  }⟩

end Example

theorem examples (hd : 2 ≤ finrank ℝ E) :
    ∃ a b : ℕ, ∃ ha : 0 < a, ∃ hb : 1 < b,
      letI : NeZero a := ⟨ha.ne'⟩
      letI : NeZero b := ⟨(Nat.zero_lt_of_lt hb).ne'⟩
      ∃ g : SimInput (SymbolPair (Fin a) b) E, Function.Injective g.f ∧
        Cost.Spans g ∧ Cost.rotations g = special E ∧ (∀ i, g.r i = Example.ratio b) ∧
        ∀ Φ : ℝ → ℝ, Young Φ → ∃ p, Series g Φ p := by
  obtain ⟨a,ha,⟨s⟩⟩ := exists_frame hd
  obtain ⟨b,hb,l⟩ := Example.choose_base (finrank ℝ E)
  letI : NeZero a := ⟨ha.ne'⟩
  letI : NeZero b := ⟨(Nat.zero_lt_of_lt hb).ne'⟩
  refine ⟨a,b,ha,hb,Example.system s b,Example.distinct s,?_,Example.rotations s,
    fun _ => rfl,fun _ => Example.series s hd hb l⟩
  have z : Young (fun _ => 0) :=
    ⟨rfl,fun _ _ => le_rfl,convexOn_const _ (convex_Ici _),by simp⟩
  exact Example.spans (s.toGenerators.tree.weights 0 hb z).some

end CutOverlaps.History.Tail
end

/-! The same examples have vanishing Kullback–Leibler divergence from the cut product. A single exponent strictly below two suffices. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open InformationTheory Junction MobiusOverlaps.Cuts

theorem entropy_density {x : ℝ} (h : 0 ≤ x) :
    klFun x ≤ 2 * |x-1| ^ ((3:ℝ)/2) := by
  rw [klFun_apply,show (3:ℝ)/2 = 1+1/2 by norm_num,Real.rpow_add_of_nonneg
    (abs_nonneg _) zero_le_one (by norm_num),Real.rpow_one,←Real.sqrt_eq_rpow]
  rcases le_total x 1 with u|u
  · rw [abs_of_nonpos (sub_nonpos.mpr u),neg_sub]
    have q : 1-x ≤ √(1-x) := by
      nlinarith only [u,h,Real.sq_sqrt (sub_nonneg.mpr u),Real.sqrt_nonneg (1-x),
        mul_nonneg h (sub_nonneg.mpr u)]
    have d : x * Real.log x ≤ x * (x-1) := by
      rcases h.eq_or_lt with rfl|p
      · simp
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos p) h
    nlinarith only [d,mul_le_mul_of_nonneg_left q (sub_nonneg.mpr u),sq_nonneg (1-x)]
  rw [abs_of_nonneg (sub_nonneg.mpr u)]
  have p := zero_lt_one.trans_le u
  have q := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr p)
  rw [Real.log_sqrt h] at q
  have a : √x - 1 ≤ √(x-1) := by
    nlinarith only [Real.sq_sqrt h,Real.sqrt_nonneg (x-1),Real.sq_sqrt (sub_nonneg.mpr u)]
  have l : Real.log x ≤ 2 * √(x-1) := by linarith only [a,q]
  nlinarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr u),Real.log_le_sub_one_of_pos p]

variable {A : Type*} [MeasurableSpace A]

theorem divergence_bound (p : Junction.Law A) :
    klDiv p.μ (joint p.μ 0) ≤
      2 * average (joint p.μ 0) (rn p.μ) (fun x => x^((3:ℝ)/2)) := by
  rw [klDiv_eq_lintegral_klFun_of_ac p.ac,average,←lintegral_const_mul' _ _ (by norm_num)]
  exact lintegral_mono fun x => (ENNReal.ofReal_le_ofReal
    (entropy_density (show 0 ≤ rn p.μ x from ENNReal.toReal_nonneg))).trans_eq
    (by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]; rfl)

theorem Sharp.divergence {p : ℕ → Junction.Law A} {Φ : ℝ → ℝ} (s : Sharp Φ p) :
    Tendsto (fun n => klDiv (p n).μ (joint (p n).μ 0)) atTop (𝓝 0) := by
  let u := (3:ℝ)/2
  have a : 0 < u := by norm_num [u]
  have h := s.moment (u := u) (by norm_num [u]) (by norm_num [u])
  have k := (ENNReal.continuous_rpow_const (y := u)).continuousAt.tendsto.comp h
  simp only [Function.comp_def,norm_eq _ _ a,←ENNReal.rpow_mul,
    one_div,inv_mul_cancel₀ a.ne',ENNReal.rpow_one,ENNReal.zero_rpow_of_pos a] at k
  have v := ENNReal.Tendsto.const_mul (a := 2) k (Or.inr (by norm_num))
  rw [mul_zero] at v
  exact tendsto_nhds_bot_mono' v (fun n => divergence_bound (p n))

end CutOverlaps.History.Tail
end
