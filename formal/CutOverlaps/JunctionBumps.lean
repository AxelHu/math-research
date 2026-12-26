import CutOverlaps.JunctionCutTensors
import CutOverlaps.JunctionTransport
import CutOverlaps.RotationFormula
import CutOverlaps.RotationShuffle

/-! Finitely many deterministic prefixes move every rotation of the hull near any prescribed target. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn
open scoped RealInnerProductSpace TensorProduct

universe u
variable {K : Type u} [Fintype K] {A : Type*} {g : A → Turn K}
    {n m r : ℕ}

open Components Phase Past Past.Dynamic Past.Quotient Packet Module
variable {s : A → RatioMark K} {U V : Turn K} {δ : ℝ}

def bump (U : Turn K) (δ : ℝ) : C(Turn K, ℝ) :=
  ⟨fun V => max 0 (1 - dist U V / δ), by fun_prop⟩

theorem bump_nonneg (U V : Turn K) (δ : ℝ) : 0 ≤ bump U δ V := le_max_left _ _

theorem bump_high (hd : 0 < δ) (h : dist U V < δ/2) : 1/2 ≤ bump U δ V := by
  refine le_trans ?_ (le_max_right _ _)
  have e := (div_lt_iff₀ hd).mpr (show dist U V < 1/2 * δ by linarith)
  linarith

theorem bump_le (hd : 0 < δ) (U V : Turn K) : bump U δ V ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (div_nonneg dist_nonneg hd.le))

theorem bump_zero (hd : 0 < δ) (h : ¬ dist U V < δ) : bump U δ V = 0 :=
  max_eq_left (sub_nonpos.mpr ((one_le_div hd).mpr (not_lt.mp h)))

theorem prefixes (hu : U ∈ hull s) (hd : 0 < δ) :
    ∃ C : Finset (List A), ∀ V ∈ hull s,
      ∃ w ∈ C, 1/2 ≤ bump U δ (Shuffle.rotation s w * V) := by
  let B (w : List A) := {V | dist U (Shuffle.rotation s w * V) < δ/2}
  have op (w) : IsOpen (B w) := isOpen_lt (by fun_prop) continuous_const
  have cov : (hull s : Set (Turn K)) ⊆ ⋃ w, B w := by
    intro V hv
    obtain ⟨_,⟨w,rfl⟩,near⟩ := Metric.mem_closure_iff.mp
      (Shuffle.dense s ((hull s).mul_mem hu ((hull s).inv_mem hv))) _ (half_pos hd)
    have hit := (Rotor.right V _ _).trans_lt near
    rw [inv_mul_cancel_right] at hit
    exact mem_iUnion.mpr ⟨w,hit⟩
  have co : IsCompact (hull s : Set (Turn K)) :=
    (Nearby.generated s).isClosed_topologicalClosure.isCompact
  obtain ⟨C,h⟩ := co.elim_finite_subcover B op cov
  refine ⟨C,fun V hv => ?_⟩
  obtain ⟨w,hw,hb⟩ := mem_iUnion₂.mp (h hv)
  exact ⟨w,hw,bump_high hd hb⟩
end Bridge
end CutOverlaps.History.Junction
end

/-! Uniformly many colors suffice for the exterior posteriors at every sufficiently large word length. Neither mixing nor boundedness of the original density is required. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {r n m : ℕ} {p : Law A}

theorem coloring (p : Law A) {ζ τ : ℝ} (pz : 0 < ζ) (pt : 0 < τ) :
    ∃ (L : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ᶠ n in atTop,
      ∃ (B : Set (Word A n)) (color : Word A n → Fin L),
        p.μ.real {x | block 0 n x ∉ B} ≤ ζ ∧ ∀ v ∈ B, ∀ H, MeasurableSet H →
          outside p v H ≤ C * (joint p.μ 0).real H + τ ∧
          ∀ w ∈ B, color w = color v → outside p v H ≤ outside p w H + τ := by
  let a := τ/2
  have pa : 0 < a := half_pos pt
  let ε := (ζ/8)*a
  obtain ⟨r,⟨s⟩⟩ := (seams p (show 0 < ε by unfold ε;positivity)).exists
  obtain ⟨F,price⟩ := finite_values (μ := p.μ) (measurable_block 0 r)
    (show 0 < ζ/4 by positivity)
  let e := Fintype.equivFin (Option F × Option F)
  refine ⟨Fintype.card (Option F × Option F),s.M^2,one_le_pow₀ s.big,?_⟩
  filter_upwards [eventually_ge_atTop r] with n hr
  obtain ⟨V,small,fit⟩ := s.good_band hr pa
  let B := {v | v ∈ V ∧ leftEdge hr v ∈ F ∧ rightEdge hr v ∈ F}
  refine ⟨B,e ∘ palette F hr,?_,?_⟩
  · let X := {x | leftEdge hr (block 0 n x) ∉ F}
    let Y := {x | rightEdge hr (block 0 n x) ∉ F}
    have sub : {x | block 0 n x ∉ B} ⊆ block 0 n ⁻¹' Vᶜ ∪ (X ∪ Y) := by
      intro x no
      by_contra h
      simp only [mem_union,mem_preimage,mem_compl_iff,X,Y,mem_setOf_eq,not_or,not_not] at h
      exact no h
    have b := fringe_cost p F hr
    refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
      ((add_le_add small ((measureReal_union_le X Y).trans
        (add_le_add (b.1.le.trans price) (b.2.le.trans price)))).trans ?_))
    have eq : (ε+ε)/a = ζ/4 := by unfold ε;field_simp;ring
    rw [eq]
    linarith
  intro v hv H mh
  have dv := abs_le.mp (fit v hv.1 H mh)
  unfold Seam.residual at dv
  constructor
  · linarith only [dv.2,s.model_le (leftEdge hr v) (rightEdge hr v) mh,pt,
      show a = τ/2 from rfl]
  intro w hw same
  obtain ⟨x,y⟩ := palette_eq hr hv.2.1 hv.2.2 hw.2.1 hw.2.2 (e.injective same)
  have dw := (abs_le.mp (fit w hw.1 H mh)).1
  rw [Seam.residual,x,y] at dw
  linarith only [dv.2,dw,show a = τ/2 from rfl]

end Bridge
end CutOverlaps.History.Junction
end

/-! Reading rotations and terminal letters in the same path representation. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn
open scoped RealInnerProductSpace TensorProduct

universe u
variable {K : Type u} [Fintype K] {A : Type*} {g : A → Turn K}
    {n m r : ℕ}

open Components Phase Past Past.Dynamic Past.Quotient Packet Module
variable {s : A → RatioMark K} {U V : Turn K} {δ : ℝ}

def letters (s : A → RatioMark K) (i : A) := (s i).unitaryPart

theorem on_block (s : A → RatioMark K) (x : Path A) (n : ℕ) :
    Shuffle.rotation s (List.ofFn (MobiusOverlaps.Cuts.block 0 n x)) = product (letters s) x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ',List.concat_eq_append,Shuffle.append]
    change Shuffle.rotation s (List.ofFn (MobiusOverlaps.Cuts.block 0 n x)) * _ = _
    rw [ih]
    have h : MobiusOverlaps.Cuts.block 0 (n+1) x (Fin.last n) = x n := by simp [MobiusOverlaps.Cuts.block]
    rw [h,show Shuffle.rotation s [x n] = letters s (x n) by simp [Shuffle.rotation,letters]]
    rfl

theorem at_hull (s : A → RatioMark K) (x : Path A) (n : ℕ) :
    product (letters s) x n ∈ hull s := by
  rw [←on_block]
  exact Shuffle.rotation_mem s _

theorem realize [Nonempty A] (s : A → RatioMark K) (w : List A) :
    ∃ x₀ : Path A, product (letters s) x₀ w.length = Shuffle.rotation s w := by
  refine ⟨MobiusOverlaps.Cuts.extend w.get,?_⟩
  rw [←on_block,read_extend,List.ofFn_get]

theorem letters_read (w : Word A r) : Reads r (bit {x | MobiusOverlaps.Cuts.block 0 r x = w}) := by
  intro x y eq
  have h : MobiusOverlaps.Cuts.block 0 r x = MobiusOverlaps.Cuts.block 0 r y := by
    funext i
    simp only [MobiusOverlaps.Cuts.block,Nat.cast_zero,zero_add]
    exact eq _ (Nat.cast_nonneg _) (by exact_mod_cast i.isLt)
  simp [bit,Set.indicator,h]

theorem endpoints (h : r ≤ n) (x : Path A) : Layer.edge h (MobiusOverlaps.Cuts.block 0 n x) =
    (MobiusOverlaps.Cuts.block 0 r x,MobiusOverlaps.Cuts.block 0 r (shift ((n-r:ℕ):ℤ) x)) := by
  refine Prod.ext rfl ?_
  funext i
  simp only [Layer.edge,MobiusOverlaps.Cuts.block,MobiusOverlaps.Cuts.shift,Nat.cast_zero,zero_add,Nat.cast_add]
  rw [add_comm]
end Bridge
end CutOverlaps.History.Junction
end

/-! One correction from a fixed finite list has uniformly positive average. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn
open scoped RealInnerProductSpace TensorProduct

universe u
variable {K : Type u} [Fintype K] {A : Type*} {g : A → Turn K}
    {n m r : ℕ}

open Components Phase Past Past.Dynamic Past.Quotient Packet Module
variable {s : A → RatioMark K} {U V : Turn K} {δ : ℝ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A}

def returnMean (p : Law A) (s : A → RatioMark K) (U : Turn K) (δ : ℝ)
    (n : ℕ) (w : List A) :=
  ∫ x, bump U δ (Shuffle.rotation s w * product (letters s) x n) ∂p.μ

theorem choose_prefix (p : Law A) (hu : U ∈ hull s) (hd : 0 < δ) :
    ∃ (C : Finset (List A)) (a : ℝ), 0 < a ∧ ∀ n, ∃ w ∈ C, a ≤ returnMean p s U δ n w := by
  obtain ⟨C,cover⟩ := prefixes hu hd
  let a : ℝ := 1 / (4 * (C.card+1:ℝ))
  have pa : 0 < a := by unfold a; positivity
  refine ⟨C,a,pa,fun n => ?_⟩
  let f := fun (w : List A) (x : Path A) =>
    bump U δ (Shuffle.rotation s w * product (letters s) x n)
  have it (w) : Integrable (f w) p.μ := by
    have t : Reads n (f w) := fun x y h =>
      congrArg (fun V => bump U δ (Shuffle.rotation s w * V)) (product_reads _ n x y h)
    exact real_int p t.meas (fun _ => (abs_of_nonneg (bump_nonneg _ _ _)).le.trans (bump_le hd _ _))
  have e (x : Path A) : (1/2:ℝ) ≤ ∑ w ∈ C, f w x := by
    obtain ⟨w,hw,h⟩ := cover _ (at_hull s x n)
    exact h.trans (Finset.single_le_sum (f := fun w => f w x)
      (fun _ _ => bump_nonneg _ _ _) hw)
  have b := integral_mono (integrable_const _) (integrable_finset_sum C fun w _ => it w) e
  rw [integral_finset_sum _ (fun w _ => it w),integral_const,probReal_univ,one_smul] at b
  by_contra! h
  have bound := b.trans (Finset.sum_le_sum (g := fun _ => a)
    (fun w hw => (h w hw).le))
  rw [Finset.sum_const,nsmul_eq_mul] at bound
  have eq : 4 * ((C.card:ℝ)+1) * a = 1 := by
    unfold a
    field_simp
  nlinarith only [eq,pa,bound]
end Bridge
end CutOverlaps.History.Junction
end

/-! An observed bump lies under the true event with the same two edges. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn
open scoped RealInnerProductSpace TensorProduct

universe u
variable {K : Type u} [Fintype K] {A : Type*} {g : A → Turn K}
    {n m r : ℕ}

open Components Phase Past Past.Dynamic Past.Quotient Packet Module
variable {s : A → RatioMark K} {U V : Turn K} {δ : ℝ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A}

def visit (s : A → RatioMark K) (U : Turn K) (δ : ℝ) (w : List A) :=
  dist U (Shuffle.rotation s w) < δ

def paid (p : Law A) (s : A → RatioMark K) (U : Turn K) (δ : ℝ)
    (h : r ≤ n) (a b : Word A r) :=
  (Layer.source p n).real {w | Layer.edge h w = (a,b) ∧ visit s U δ (List.ofFn w)}

omit [MeasurableSingletonClass A] [Countable A] in
theorem paid_nn (p : Law A) (s : A → RatioMark K) (U : Turn K) (δ : ℝ)
    (h : r ≤ n) (a b : Word A r) : 0 ≤ paid p s U δ h a b := measureReal_nonneg

theorem upper_bump (p : Law A) (s : A → RatioMark K) (U : Turn K) (hd : 0 < δ)
    (h : r ≤ n) (a b : Word A r) :
    (tested (letters s) (letters_m a) (letters_read b) n).eval p (bump U δ) ≤
    paid p s U δ h a b := by
  let F := {w | Layer.edge h w = (a,b) ∧ visit s U δ (List.ofFn w)}
  have mf : MeasurableSet F := (Set.to_countable _).measurableSet
  let B := MobiusOverlaps.Cuts.block 0 n ⁻¹' F
  have mb : MeasurableSet B := measurable_block _ _ mf
  have eq : paid p s U δ h a b = ∫ x, bit B x ∂p.μ := by
    rw [paid,Layer.source,map_measureReal_apply (measurable_block _ _) mf]
    simp [bit,integral_indicator mb,B]
  rw [eq]
  let t := tested (letters s) (letters_m a) (letters_read b) n
  apply integral_mono (t.it p _) (real_int p (bit_m mb) (bit_abs _))
  intro x
  have e : x ∈ B ↔ MobiusOverlaps.Cuts.block 0 r x = a ∧ MobiusOverlaps.Cuts.block 0 r (shift ((n-r:ℕ):ℤ) x) = b ∧
      dist U (product (letters s) x n) < δ := by
    simp only [B,mem_preimage,F,mem_setOf_eq,endpoints h,Prod.mk.injEq,visit,
      on_block,and_assoc]
  by_cases l : MobiusOverlaps.Cuts.block 0 r x = a
  · by_cases u : MobiusOverlaps.Cuts.block 0 r (shift ((n-r:ℕ):ℤ) x) = b
    · by_cases v : dist U (product (letters s) x n) < δ
      · simpa [t,tested,bit,Set.indicator,e,l,u,v] using
          bump_le hd U (product (letters s) x n)
      simp [t,tested,bit,Set.indicator,e,l,u,v,bump_zero hd v]
    simp [t,tested,bit,Set.indicator,e,l,u]
  simp [t,tested,bit,Set.indicator,e,l]
end Bridge
end CutOverlaps.History.Junction
end

/-! A successful correction works at once for any fixed pair of endpoints. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn
open scoped RealInnerProductSpace TensorProduct

universe u
variable {K : Type u} [Fintype K] {A : Type*} {g : A → Turn K}
    {n m r : ℕ}

open Components Phase Past Past.Dynamic Past.Quotient Packet Module
variable {s : A → RatioMark K} {U V : Turn K} {δ : ℝ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A}

theorem candidate [Nonempty A] (tr : CommonStates.Readout.Trivial p.pair)
    (pos : AllLetters p) (s : A → RatioMark K) (U : Turn K) (hd : 0 < δ)
    (w : List A) (a b : Word A r) {t : ℝ} (pt : 0 < t) :
    ∀ᶠ n : ℕ in atTop, t ≤ returnMean p s U δ n w →
      ∀ h : r ≤ w.length+n, t/2 * mass p a * mass p b ≤ paid p s U δ h a b := by
  have nn := mul_nonneg (mass_nn p a) (mass_nn p b)
  rcases nn.eq_or_lt with z|z
  · refine Eventually.of_forall fun n _ h => ?_
    rw [mul_assoc,←z,mul_zero]
    exact paid_nn _ _ _ _ _ _ _
  obtain ⟨x₀,eq⟩ := realize s w
  have l := translate tr pos (letters_m a) (letters_read b)
    (letters s) x₀ w.length (bump U δ)
  have pe := mul_pos (half_pos pt) z
  filter_upwards [l.eventually (lt_mem_nhds (neg_lt_zero.mpr pe))] with n hn
  intro high h
  apply le_trans _ (upper_bump p s U hd h a b)
  rw [eq] at hn
  let j := (tested (letters s) (letters_m a) (letters_read b) (w.length+n)).eval
    p (bump U δ)
  change -(t/2 * (mass p a * mass p b)) < j -
    mass p a * mass p b * returnMean p s U δ n w at hn
  change t/2 * mass p a * mass p b ≤ j
  linarith only [hn,mul_le_mul_of_nonneg_left high z.le]
end Bridge
end CutOverlaps.History.Junction
end

/-! A single length works for an arbitrary finite edge menu. The lower density depends on the target ball alone. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn
open scoped RealInnerProductSpace TensorProduct

universe u
variable {K : Type u} [Fintype K] {A : Type*} {g : A → Turn K}
    {n m r : ℕ}

open Components Phase Past Past.Dynamic Past.Quotient Packet Module
variable {s : A → RatioMark K} {U V : Turn K} {δ : ℝ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A}

theorem lands [Nonempty A] (tr : CommonStates.Readout.Trivial p.pair)
    (pos : AllLetters p) (hu : U ∈ hull s) (hd : 0 < δ) :
    Layer.Lands p (visit s U δ) := by
  obtain ⟨C,t,pt,good⟩ := choose_prefix p hu hd
  refine ⟨t/2,half_pos pt,fun r N F => ?_⟩
  have main : ∀ᶠ n in atTop, ∀ w ∈ C, ∀ a ∈ F, ∀ b ∈ F,
      t ≤ returnMean p s U δ n w →
        ∀ h : r ≤ w.length+n, t/2 * mass p a * mass p b ≤ paid p s U δ h a b := by
    refine C.eventually_all.mpr fun w _ => F.eventually_all.mpr fun a _ =>
      F.eventually_all.mpr fun b _ => candidate tr pos s U hd w a b pt
  obtain ⟨n,hit,large⟩ := (main.and (eventually_ge_atTop (r+N))).exists
  obtain ⟨w,hw,h⟩ := good n
  refine ⟨w.length+n,by omega,by omega,?_⟩
  intro a ha b hb
  exact hit w hw a ha b hb h _
end Bridge
end CutOverlaps.History.Junction
end

/-! Use the rotations of the identity component as an auxiliary alphabet. Its kernel contains the original kernel. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn
open scoped RealInnerProductSpace TensorProduct

universe u
variable {K : Type u} [Fintype K] {A : Type*} {g : A → Turn K}
    {n m r : ℕ}

open Components Phase Past Past.Dynamic Past.Quotient Packet Module
variable {s : A → RatioMark K} {U V : Turn K} {δ : ℝ}

def alphabet (s : A → RatioMark K) (v : Shuffle.inside s) : RatioMark K where
  act := v.val.toLinearEquiv.toAddEquiv.toAddMonoidHom
  ratio := 1
  pos := zero_lt_one
  small := le_rfl
  metric x y := (v.val.isometry.dist_eq x y).trans (one_mul _).symm

theorem get_letter (v : Shuffle.inside s) : (alphabet s v).unitaryPart = v.val := by
  apply DFunLike.ext
  intro x
  have e := (alphabet s v).act_unitary x
  change v.val x = (1:ℝ) • _ at e
  rw [one_smul] at e
  exact e.symm

theorem inclusion (s : A → RatioMark K) :
    Shuffle.inside s ≤ Shuffle.inside (alphabet s) := by
  change (component (hull s) : Set (Turn K)) ⊆ (component (hull (alphabet s)) : Set (Turn K))
  rw [component_eq (hull (alphabet s))]
  refine (connected (hull s)).subset_connectedComponentIn (Subgroup.one_mem _) ?_
  intro v hv
  have t := (Nearby.generated (alphabet s)).le_topologicalClosure
    (Nearby.letters (alphabet s) (⟨v,hv⟩ : Shuffle.inside s))
  rw [get_letter] at t
  exact t

theorem lift_kernel (s : A → RatioMark K) :
    CompactTurn.kernel s ≤ CompactTurn.kernel (alphabet s) := by
  apply Subgroup.topologicalClosure_mono
  exact Subgroup.commutator_mono (inclusion s) (inclusion s)
end Bridge
end CutOverlaps.History.Junction
end

/-! Within the identity component, permutations differ by an element of the closed commutator subgroup. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn
open scoped RealInnerProductSpace TensorProduct

universe u
variable {K : Type u} [Fintype K] {A : Type*} {g : A → Turn K}
    {n m r : ℕ}

open Components Phase Past Past.Dynamic Past.Quotient Packet Module
variable {s : A → RatioMark K} {U V : Turn K} {δ : ℝ}

theorem perm_kernel {X : Type*} {f : X → Turn K} (hf : ∀ x, f x ∈ Shuffle.inside s)
    {u v : List X} (p : u.Perm v) :
    (u.map f).prod * (v.map f).prod⁻¹ ∈ CompactTurn.kernel s := by
  induction p with
  | nil => simp
  | cons a _ =>
    rename_i h
    simp only [List.map_cons,List.prod_cons,mul_inv_rev]
    simpa only [mul_assoc] using Shuffle.conjugate (CompactTurn.within (hull s) (hf a)) h
  | swap a b l =>
    simp only [List.map_cons,List.prod_cons,mul_inv_rev]
    have h : f b * f a * (f b)⁻¹ * (f a)⁻¹ ∈ CompactTurn.kernel s :=
      bracket (hf b) (hf a)
    convert h using 1
    group
  | trans _ _ h g =>
    simpa only [mul_assoc,inv_mul_cancel_left] using (CompactTurn.kernel s).mul_mem h g

theorem component_radius (s : A → RatioMark K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ V ∈ Shuffle.inside s, ∀ W ∈ hull s, dist V W < δ →
        W ∈ Shuffle.inside s := by
  letI : CompactSpace (hull s) :=
    isCompact_iff_compactSpace.mp (Nearby.generated s).isClosed_topologicalClosure.isCompact
  obtain ⟨δ,pd,b⟩ := radius (hull s)
  refine ⟨δ,pd,fun V hv W hw e => ?_⟩
  have small : Rotor.step (W*V⁻¹) < δ := by
    have same := Rotor.right V⁻¹ W V
    rw [mul_inv_cancel] at same
    exact same.trans_lt ((dist_comm W V).trans_lt e)
  have c := b (W*V⁻¹) ((hull s).mul_mem hw ((hull s).inv_mem (CompactTurn.within _ hv))) small
  simpa only [inv_mul_cancel_right] using (Shuffle.inside s).mul_mem c hv
end Bridge
end CutOverlaps.History.Junction
end

/-! Realize list permutations by permutations of positions, keeping repeated entries distinct. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn
open scoped RealInnerProductSpace TensorProduct

universe u
variable {K : Type u} [Fintype K] {A : Type*} {g : A → Turn K}
    {n m r : ℕ}

open Components Phase Past Past.Dynamic Past.Quotient Packet Module
variable {s : A → RatioMark K} {U V : Turn K} {δ : ℝ}

theorem match_indices {u v : List A} (h : v.Perm u) :
    ∃ σ : Fin v.length ≃ Fin u.length, ∀ i, u.get (σ i) = v.get i := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | @cons a l t _ ih =>
    obtain ⟨e,he⟩ := ih
    let σ := (finSuccEquiv l.length).trans
      ((Equiv.optionCongr e).trans (finSuccEquiv t.length).symm)
    have hm : σ 0 = 0 := by simp [σ]
    have hs (i : Fin l.length) : σ i.succ = (e i).succ := by simp [σ]
    refine ⟨σ,?_⟩
    change ∀ i : Fin (l.length+1), (a :: t).get (σ i) = (a :: l).get i
    intro i
    cases i using Fin.cases with
    | zero => rw [hm];rfl
    | succ i => rw [hs];exact he i
  | swap a b t =>
    let σ := Equiv.swap (0 : Fin (t.length+2)) (Fin.succ 0)
    refine ⟨σ,?_⟩
    change ∀ i : Fin (t.length+2), (a :: b :: t).get (σ i) = (b :: a :: t).get i
    intro i
    cases i using Fin.cases with
    | zero => rw [show σ 0 = Fin.succ 0 from Equiv.swap_apply_left _ _]; rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rw [show σ (Fin.succ 0) = 0 from Equiv.swap_apply_right _ _]; rfl
      | succ i =>
        have e : σ i.succ.succ = i.succ.succ :=
          Equiv.swap_apply_of_ne_of_ne (by simp) (fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h))
        rw [e]; rfl
  | trans _ _ hl hr =>
    obtain ⟨a,ea⟩ := hl
    obtain ⟨b,eb⟩ := hr
    exact ⟨a.trans b,fun i => (eb (a i)).trans (ea i)⟩

theorem perm_tuple {u : Fin n → A} {v : List A} (h : v.Perm (List.ofFn u)) :
    ∃ σ : Equiv.Perm (Fin n), List.ofFn (u ∘ σ) = v := by
  obtain ⟨e,he⟩ := match_indices h
  let a := finCongr (h.length_eq.trans (List.length_ofFn (f := u))).symm
  let b := finCongr (List.length_ofFn (f := u))
  let σ := a.trans (e.trans b)
  have eq : u ∘ σ = v.get ∘ a := by
    ext i
    simpa [σ,b] using he (a i)
  refine ⟨σ,?_⟩
  rw [eq]
  have same (t : List A) (h : n = t.length) : List.ofFn (t.get ∘ finCongr h) = t := by
    subst n
    exact List.ofFn_get t
  exact same _ _
end Bridge
end CutOverlaps.History.Junction
end

/-! An ordered tuple of component elements whose permutations approximate all requested targets. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn
open scoped RealInnerProductSpace TensorProduct

universe u
variable {K : Type u} [Fintype K] {A : Type*} {g : A → Turn K}
    {n m r : ℕ}

open Components Phase Past Past.Dynamic Past.Quotient Packet Module
variable {s : A → RatioMark K} {U V : Turn K} {δ : ℝ}

variable {I : Type*} [Fintype I] [Nonempty I]

theorem patterns (Y : I → CompactTurn.kernel s) (hd : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ ∃ (V : Fin k → Shuffle.inside s) (σ : I → Equiv.Perm (Fin k)),
      ∀ i, dist (Y i).val ((List.ofFn (V ∘ σ i)).map Subtype.val).prod < δ := by
  obtain ⟨w,live,perm,_,near⟩ := Shuffle.targets
    (s := alphabet s) (Y := fun i => (Y i).val)
    (fun i => lift_kernel s (Y i).property) hd
  let j := Classical.arbitrary I
  have e (i : I) : (w i).Perm (List.ofFn (w j).get) := by
    rw [List.ofFn_get]
    exact perm i j
  choose σ eq using fun i => perm_tuple (e i)
  refine ⟨_,List.length_pos_iff.mpr (live j),(w j).get,σ,fun i => ?_⟩
  rw [eq]
  simpa only [Shuffle.rotation,get_letter] using near i

omit [Fintype I] [Nonempty I] in
theorem product_error {X : Type*} (a b : X → Turn K) (h : ∀ i, dist (a i) (b i) ≤ δ)
    (l : List X) : dist (l.map a).prod (l.map b).prod ≤ l.length * δ := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    apply (mul_dist _ _ _ _).trans
    linarith only [h i,ih]

omit [Fintype I] [Nonempty I] in
theorem product_pieces {X : Type*} (s : A → RatioMark K) (w : X → List A) (l : List X) :
    Shuffle.rotation s (l.map w).flatten = (l.map (Shuffle.rotation s ∘ w)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,List.flatten_cons,Shuffle.append,ih,List.prod_cons,
      Function.comp_apply]
end Bridge
end CutOverlaps.History.Junction
end

/-! Rotation and ratio of concatenated blocks. Every block may have its own length. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn
open scoped RealInnerProductSpace TensorProduct

universe u
variable {K : Type u} [Fintype K] {A : Type*} {g : A → Turn K}
    {n m r : ℕ}

open Components Phase Past Past.Dynamic Past.Quotient Packet Module
variable {s : A → RatioMark K} {U V : Turn K} {δ : ℝ}

variable {k : ℕ}

def pieces (w : Fin k → List A) (σ : Equiv.Perm (Fin k)) :=
  (List.ofFn (w ∘ σ)).flatten

theorem turn_pieces (s : A → RatioMark K) (w : Fin k → List A) (σ : Equiv.Perm (Fin k)) :
    Shuffle.rotation s (pieces w σ) =
      ((List.ofFn σ).map (Shuffle.rotation s ∘ w)).prod := by
  rw [←product_pieces,List.map_ofFn]
  rfl

theorem indices_perm (σ τ : Equiv.Perm (Fin k)) :
    (List.ofFn σ).Perm (List.ofFn τ) :=
  (σ.ofFn_comp_perm id).trans (τ.ofFn_comp_perm id).symm

theorem same_ratio (s : A → RatioMark K) (w : Fin k → List A) (σ τ : Equiv.Perm (Fin k)) :
    (Shuffle.mark s (pieces w σ)).ratio = (Shuffle.mark s (pieces w τ)).ratio := by
  have h := ((indices_perm σ τ).map w).flatten
  rw [List.map_ofFn,List.map_ofFn] at h
  rw [Shuffle.ratio,Shuffle.ratio]
  exact (h.map _).prod_eq

theorem coset_pieces {w : Fin k → List A} (ok : ∀ i, Shuffle.rotation s (w i) ∈ Shuffle.inside s)
    (σ τ : Equiv.Perm (Fin k)) :
    Shuffle.rotation s (pieces w σ) * (Shuffle.rotation s (pieces w τ))⁻¹ ∈
      CompactTurn.kernel s := by
  rw [turn_pieces,turn_pieces]
  exact perm_kernel (f := Shuffle.rotation s ∘ w) ok (indices_perm σ τ)

theorem close_pieces (s : A → RatioMark K) (w : Fin k → List A) (V : Fin k → Shuffle.inside s)
    (ok : ∀ i, visit s (V i).val δ (w i)) (σ : Equiv.Perm (Fin k)) :
    dist ((List.ofFn (V ∘ σ)).map Subtype.val).prod (Shuffle.rotation s (pieces w σ))
      ≤ k * δ := by
  have e := product_error (Subtype.val ∘ V) (Shuffle.rotation s ∘ w)
    (fun i => (show dist (V i).val (Shuffle.rotation s (w i)) < δ from ok i).le)
    (List.ofFn σ)
  rw [turn_pieces]
  simp only [List.map_ofFn,List.length_ofFn,Function.comp_def] at e ⊢
  exact e
end Bridge
end CutOverlaps.History.Junction
end

/-! Choose a common tuple of variable length blocks. Their orders meet all target balls and belong to exactly one coset. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn
open scoped RealInnerProductSpace TensorProduct

universe u
variable {K : Type u} [Fintype K] {A : Type*} {g : A → Turn K}
    {n m r : ℕ}

open Components Phase Past Past.Dynamic Past.Quotient Packet Module
variable {s : A → RatioMark K} {U V : Turn K} {δ : ℝ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A}

variable {I : Type*} [Fintype I] [Nonempty I]

theorem menu [Nonempty A] (tr : CommonStates.Readout.Trivial p.pair)
    (pos : AllLetters p) (Y : I → CompactTurn.kernel s) (hd : 0 < δ) :
    ∃ (k : ℕ) (P : Fin k → List A → Prop) (σ : I → Equiv.Perm (Fin k)),
      Layer.Simultaneous p P ∧ ∀ w : Fin k → List A, (∀ i, P i (w i)) →
        (∀ i, dist (Y i).val (Shuffle.rotation s (pieces w (σ i))) < δ) ∧
        ∀ i j, Shuffle.rotation s (pieces w (σ i)) *
          (Shuffle.rotation s (pieces w (σ j)))⁻¹ ∈ CompactTurn.kernel s := by
  obtain ⟨k,hk,V,σ,near⟩ := patterns Y (half_pos hd)
  obtain ⟨ε,pe,stay⟩ := component_radius s
  let t := min ε (δ/2 / k)
  have pt : 0 < t := lt_min pe (by positivity)
  let P := fun i => visit s (V i).val t
  have hp (i) : Layer.Lands p (P i) :=
    lands tr pos (CompactTurn.within _ (V i).property) pt
  refine ⟨k,P,σ,Layer.simultaneous p hk P hp,?_⟩
  intro w hw
  have active (i) : Shuffle.rotation s (w i) ∈ Shuffle.inside s :=
    stay _ (V i).property _ (Shuffle.rotation_mem _ _)
      (lt_of_lt_of_le (hw i) (min_le_left _ _))
  refine ⟨fun i => ?_,fun i j => coset_pieces active (σ i) (σ j)⟩
  have bound := close_pieces s w V hw (σ i)
  have scale : (k:ℝ) * t ≤ δ/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < (k:ℝ))).mp (min_le_right _ _)
  apply lt_of_le_of_lt (dist_triangle _ _ _)
  rw [←add_halves δ]
  exact add_lt_add_of_lt_of_le (near i) (bound.trans scale)
end Bridge
end CutOverlaps.History.Junction
end

/-! A net of orders in a right coset gives a spread law. Common exterior blocks transport that law without loss. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn
open scoped RealInnerProductSpace TensorProduct

universe u
variable {K : Type u} [Fintype K] {A : Type*} {g : A → Turn K}
    {n m r : ℕ}

open Components Phase Past Past.Dynamic Past.Quotient Packet Module
variable {s : A → RatioMark K} {U V : Turn K} {δ : ℝ}
open WordTurn Cone Offer Sieve Forecast LocalRatio Bind
variable [MeasurableSpace (CompactTurn.kernel s)] {μ : Measure (CompactTurn.kernel s)}
    [BorelSpace (CompactTurn.kernel s)] [CompactSpace (CompactTurn.kernel s)]
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {u t : ℝ}

variable {I : Type*} [Fintype I]

omit [IsProbabilityMeasure μ] in
theorem frame {q : I → ℝ} {f : I → RatioMark K} {a b : RatioMark K}
    (h : WordTurn.label μ u q f) (ha : a.unitaryPart ∈ hull s)
    (hb : b.unitaryPart ∈ hull s) : WordTurn.label μ u q (fun i => a * f i * b) := by
  obtain ⟨d,U,v,hU,spread,live⟩ := (h.slot True).frame ha hb 1 (hull s).one_mem
  refine ⟨d,U,v,hU,fun i hi => ?_,spread trivial⟩
  simpa only [one_mul] using live i hi

omit [MeasurableSpace (CompactTurn.kernel s)] [BorelSpace (CompactTurn.kernel s)]
    [CompactSpace (CompactTurn.kernel s)] [μ.IsHaarMeasure] [IsProbabilityMeasure μ] [Fintype I] in
theorem rebase {f : I → Turn K} (same : ∀ i j, f i * (f j)⁻¹ ∈ CompactTurn.kernel s)
    (Y : I → CompactTurn.kernel s) (base : I) (one : Y base = 1)
    (close : ∀ i, dist (Y i).val (f i) < δ)
    (net : ∀ y : CompactTurn.kernel s, ∃ i, dist y (Y i) < δ) :
    ∃ P : I → CompactTurn.kernel s, (∀ i, f i = (P i).val * f base) ∧
      ∀ y : CompactTurn.kernel s, ∃ i, dist y (P i) < δ+δ+δ := by
  let P (i : I) : CompactTurn.kernel s := ⟨_,same i base⟩
  refine ⟨P,fun i => (inv_mul_cancel_right _ _).symm,fun y => ?_⟩
  obtain ⟨i,near⟩ := net y
  have inv : dist (1 : Turn K) (f base)⁻¹ < δ := by
    simpa only [one,Subgroup.coe_one,inv_one] using
      (show dist (Y base).val⁻¹ (f base)⁻¹ < δ by rw [CompactTurn.inverse];exact close base)
  have hit := (mul_dist (Y i).val 1 (f i) (f base)⁻¹).trans_lt (add_lt_add (close i) inv)
  rw [mul_one] at hit
  exact ⟨i,(dist_triangle y (Y i) (P i)).trans_lt
    ((add_lt_add near (show dist (Y i) (P i) < δ + δ from hit)).trans_eq
      (add_assoc _ _ _).symm)⟩
end Bridge
end CutOverlaps.History.Junction
end
