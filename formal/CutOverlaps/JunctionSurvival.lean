import CutOverlaps.JunctionExchange

/-! Exponential survival can be proved on finite prefixes, without stopping on the entire past. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.History.Junction
namespace Relay
open Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {i j k m n b : ℕ} {a c δ ζ R : ℝ} {x y : Path A}

def start (v : Word A n) := {x | block 0 n x = v}

omit [Countable A] [MeasurableSingletonClass A] [MeasurableSpace A] in
theorem chunk_eq (x : Path A) (n : ℕ) : chunk n x = List.ofFn (block 0 n x) := by
  simp only [chunk,List.ofFn_injective.eq_iff]
  funext i
  simp [block]

omit [Countable A] [MeasurableSingletonClass A] [MeasurableSpace A] in
theorem shorter (le : m ≤ n) (same : block 0 n x = block 0 n y) :
    block 0 m x = block 0 m y := by
  funext i
  exact congrFun same ⟨i.val,i.isLt.trans_le le⟩

theorem rows {f g : Path A → ℝ} (u : Integrable f p.μ) (v : Integrable g p.μ)
    (le : ∀ w : Word A n, (∫ x in start w, f x ∂p.μ) ≤ ∫ x in start w, g x ∂p.μ) :
    (∫ x, f x ∂p.μ) ≤ ∫ x, g x ∂p.μ := by
  have all : (⋃ w : Word A n, start w) = univ := eq_univ_of_forall fun x =>
    mem_iUnion.mpr ⟨block 0 n x,rfl⟩
  have dis : Pairwise (Function.onFun Disjoint (start (A := A) (n := n))) := by
    intro a b ne
    exact disjoint_left.mpr fun x ha hb => ne ((show block 0 n x = a from ha).symm.trans hb)
  have meas : ∀ w : Word A n, MeasurableSet (start w) := letters_m
  rw [←setIntegral_univ,←setIntegral_univ (μ := p.μ) (f := g),←all]
  exact hasSum_le le (hasSum_integral_iUnion meas dis u.integrableOn)
    (hasSum_integral_iUnion meas dis v.integrableOn)

end Relay
end CutOverlaps.History.Junction
end

/-! Charge the failed prefix tests to a single exceptional event, common to all affine maps. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.History.Junction
namespace Relay
open Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {i j k m n b : ℕ} {a c δ ζ R : ℝ} {x y : Path A}
variable {B : ∀ i : ℕ, Set (Word A (i*b))}

def miss (B : ∀ i : ℕ, Set (Word A (i*b))) (i : ℕ) :=
  {x | block 0 (i*b) x ∉ B i}

def tally (B : ∀ i : ℕ, Set (Word A (i*b))) (k : ℕ) (x : Path A) :=
  ∑ i ∈ Finset.range k, bit (miss B i) x

theorem miss_m (B : ∀ i : ℕ, Set (Word A (i*b))) (i : ℕ) : MeasurableSet (miss B i) :=
  measurable_block _ _ (Set.to_countable (B i)ᶜ).measurableSet

theorem tally_m (B : ∀ i : ℕ, Set (Word A (i*b))) (k : ℕ) : Measurable (tally B k) :=
  Finset.measurable_sum _ (fun i _ => bit_m (miss_m B i))

omit [Countable A] [MeasurableSingletonClass A] [MeasurableSpace A] in
theorem tally_eq (B : ∀ i : ℕ, Set (Word A (i*b))) (e : block 0 (k*b) x = block 0 (k*b) y) :
    tally B k x = tally B k y := by
  apply Finset.sum_congr rfl
  intro i hi
  have h := shorter (Nat.mul_le_mul_right b (Finset.mem_range.mp hi).le) e
  simp only [bit,indicator,miss,mem_setOf_eq,h,Pi.one_apply]

omit [Countable A] [MeasurableSingletonClass A] [MeasurableSpace A] in
theorem tally_nn (B : ∀ i : ℕ, Set (Word A (i*b))) (k : ℕ) (x : Path A) :
    0 ≤ tally B k x := Finset.sum_nonneg fun _ _ => (bit_range _ _).1

theorem few (cost : ∀ i, p.μ.real (miss B i) ≤ ζ) (k : ℕ) (pk : 0 < k) :
    p.μ.real {x | (k:ℝ)/2 < tally B k x} ≤ 2 * ζ := by
  have pk' : 0 < (k:ℝ) := by exact_mod_cast pk
  have it (i) (_ : i ∈ Finset.range k) : Integrable (bit (miss B i)) p.μ :=
    unit_int (bit_m (miss_m B i)) (bit_abs _)
  let D := {x | (k:ℝ)/2 < tally B k x}
  have md : MeasurableSet D := measurableSet_lt measurable_const (tally_m B k)
  have eq : (k:ℝ)/2 * p.μ.real D ≤ ∫ x, tally B k x ∂p.μ := by
    rw [← bit_mass p md,←integral_const_mul]
    apply integral_mono ((unit_int (bit_m md) (bit_abs _)).const_mul _)
      (integrable_finset_sum _ it)
    intro x
    change (k:ℝ)/2 * bit D x ≤ tally B k x
    by_cases h : x ∈ D
    · rw [bit,indicator_of_mem h,Pi.one_apply,mul_one]; exact le_of_lt h
    rw [bit,indicator_of_notMem h,mul_zero]
    exact tally_nn _ _ _
  unfold tally at eq
  rw [integral_finset_sum _ it] at eq
  have cap : ∑ i ∈ Finset.range k, (∫ x, bit (miss B i) x ∂p.μ) ≤ k*ζ := by
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.range k) (fun i _ =>
        (bit_mass p (miss_m B i)).trans_le (cost i)))
  exact le_of_mul_le_mul_left ((eq.trans cap).trans_eq (by ring)) (half_pos pk')

end Relay
end CutOverlaps.History.Junction
end

/-! Survival after a string of tests, with a one-step saving on every eligible prefix. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.History.Junction
namespace Relay
open Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {i j k m n b : ℕ} {a c δ ζ R : ℝ} {x y : Path A}
variable {B : ∀ i : ℕ, Set (Word A (i*b))}
variable {H : ℕ → Set (Path A)}

structure Game (p : Law A) (B : ∀ i : ℕ, Set (Word A (i*b)))
    (H : ℕ → Set (Path A)) (a : ℝ) : Prop where
  measurable : ∀ k, MeasurableSet (H k)
  before : ∀ k, ∀ x y, block 0 (k*b) x = block 0 (k*b) y → x ∈ H k → y ∈ H k
  less : ∀ k, H (k+1) ⊆ H k
  saving : ∀ k, ∀ v ∈ B k, p.μ.real (start v ∩ H (k+1)) ≤ (1-a)*mass p v

def weight (B : ∀ i : ℕ, Set (Word A (i*b))) (c : ℝ) (k : ℕ) (x : Path A) :=
  Real.exp (c * (k - tally B k x))

theorem weight_int (p : Law A) (B : ∀ i : ℕ, Set (Word A (i*b))) (pc : 0 < c) (k : ℕ) :
    Integrable (weight B c k) p.μ :=
  Seam.bound_int (C := Real.exp (c*k))
    ((measurable_const.mul (measurable_const.sub (tally_m B k))).exp)
    (fun _ => (Real.exp_pos _).le) fun x =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self _ (tally_nn B k x)) pc.le)

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] in
theorem weight_step (B : ∀ i : ℕ, Set (Word A (i*b))) (c : ℝ) {v : Word A (k*b)}
    (hx : x ∈ start v) :
    weight B c (k+1) x = weight B c k x * (if v ∈ B k then Real.exp c else 1) := by
  rw [weight,weight,tally,tally,Finset.sum_range_succ,Nat.cast_add,Nat.cast_one]
  change block 0 (k*b) x = v at hx
  by_cases hv : v ∈ B k
  · have e : x ∉ miss B k := by simp [miss,hx,hv]
    rw [if_pos hv,bit,indicator_of_notMem e,add_zero,←Real.exp_add]
    ring_nf
  have e : x ∈ miss B k := by simp [miss,hx,hv]
  rw [if_neg hv,bit,indicator_of_mem e,Pi.one_apply,mul_one]
  ring_nf

end Relay
end CutOverlaps.History.Junction
end

/-! Each eligible test pays for one factor in the exponential moment. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.History.Junction
namespace Relay
open Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {i j k m n b : ℕ} {a c δ ζ R : ℝ} {x y : Path A}
variable {B : ∀ i : ℕ, Set (Word A (i*b))}
variable {H : ℕ → Set (Path A)}

omit [Countable A] in
theorem table (g : Game p B H a) (save : (1-a)*Real.exp c ≤ 1)
    (k : ℕ) (v : Word A (k*b)) :
    (∫ x in start v, (H (k+1)).indicator (weight B c (k+1)) x ∂p.μ) ≤
      (∫ x in start v, (H k).indicator (weight B c k) x ∂p.μ) := by
  have sub : start v ∩ H (k+1) ⊆ start v ∩ H k := inter_subset_inter_right _ (g.less k)
  rw [setIntegral_indicator (g.measurable _),setIntegral_indicator (g.measurable _)]
  by_cases live : (start v ∩ H k).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp live,not_nonempty_iff_eq_empty.mp (mt (fun h =>
      h.mono sub) live)]
    simp
  obtain ⟨z,hz,ok⟩ := live
  have ms : MeasurableSet (start v) := letters_m _
  have all : start v ∩ H k = start v :=
    inter_eq_self_of_subset_left (fun x hx => g.before k z x
      ((show block 0 (k*b) z = v from hz).trans (Eq.symm hx)) ok)
  have flat (x) (hx : x ∈ start v) : weight B c k x = weight B c k z := by
    rw [weight,weight,tally_eq B ((show block 0 (k*b) x = v from hx).trans (Eq.symm hz))]
  let r := if v ∈ B k then Real.exp c else 1
  have next : EqOn (weight B c (k+1)) (fun _ => weight B c k z * r) (start v ∩ H (k+1)) :=
    fun x hx => (weight_step B c hx.1).trans (congrArg (· * r) (flat x hx.1))
  rw [all,setIntegral_congr_fun (ms.inter (g.measurable _)) next,
    setIntegral_congr_fun ms (show EqOn (weight B c k) (fun _ => weight B c k z) (start v)
      from flat),setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_comm _ r,
    ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  by_cases good : v ∈ B k
  · rw [show r = Real.exp c from if_pos good]
    refine (mul_le_mul_of_nonneg_right (g.saving k v good) (Real.exp_pos _).le).trans ?_
    rw [mul_comm _ (mass p v),mul_assoc]
    exact mul_le_of_le_one_right (mass_nn _ _) save
  rw [show r = 1 from if_neg good,mul_one]
  exact measureReal_mono inter_subset_left

theorem exponential (g : Game p B H a) (pc : 0 < c) (save : (1-a)*Real.exp c ≤ 1)
    (k : ℕ) : (∫ x, (H k).indicator (weight B c k) x ∂p.μ) ≤ 1 := by
  induction k with
  | zero =>
    have eq : weight B c 0 = fun _ => 1 := by ext; simp [weight,tally]
    rw [eq,integral_indicator_const _ (g.measurable _),smul_eq_mul,mul_one]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  | succ k ih =>
    exact le_trans (rows ((weight_int _ _ pc _).indicator (g.measurable _))
      ((weight_int _ _ pc _).indicator (g.measurable _)) (table g save k)) ih

end Relay
end CutOverlaps.History.Junction
end

/-! No independence or ergodic rate is needed for repeated probes. The shared loss is paid only once. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.History.Junction
namespace Relay
open Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {i j k m n b : ℕ} {a c δ ζ R : ℝ} {x y : Path A}
variable {B : ∀ i : ℕ, Set (Word A (i*b))}
variable {H : ℕ → Set (Path A)}

def enough (B : ∀ i : ℕ, Set (Word A (i*b))) (k : ℕ) :=
  {x | tally B k x ≤ (k:ℝ)/2}

theorem enough_m (B : ∀ i : ℕ, Set (Word A (i*b))) (k : ℕ) :
    MeasurableSet (enough B k) := measurableSet_le (tally_m B k) measurable_const

theorem enough_high (cost : ∀ i, p.μ.real (miss B i) ≤ ζ) (k : ℕ) (pk : 0 < k) :
    p.μ.real (enough B k)ᶜ ≤ 2 * ζ := by
  simpa only [enough,compl_setOf,not_le] using few cost k pk

theorem survival (g : Game p B H a) (pa : 0 < a) (k : ℕ) :
    p.μ.real (H k ∩ enough B k) ≤ Real.exp (-(Real.log (1+a)*((k:ℝ)/2))) := by
  let c := Real.log (1+a)
  have pc : 0 < c := Real.log_pos (by linarith)
  have save : (1-a)*Real.exp c ≤ 1 := by
    rw [show Real.exp c = 1+a from Real.exp_log (by positivity)]
    nlinarith
  rw [Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _)]
  let D := H k ∩ enough B k
  have md := (g.measurable k).inter (enough_m B k)
  rw [← bit_mass p md,← integral_mul_const]
  refine le_trans (integral_mono ((unit_int (bit_m md) (bit_abs _)).mul_const _)
    ((weight_int _ _ pc _).indicator (g.measurable _)) ?_) (exponential g pc save k)
  intro x
  change bit D x * _ ≤ (H k).indicator (weight B c k) x
  by_cases hx : x ∈ D
  · rw [bit,indicator_of_mem hx,Pi.one_apply,one_mul,indicator_of_mem hx.1,weight]
    have h : tally B k x ≤ k/2 := hx.2
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) pc.le)
  rw [bit,indicator_of_notMem hx,zero_mul]
  exact indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _

end Relay
end CutOverlaps.History.Junction
end

/-! Composition on the right preserves the full size of the slope up to the exact ratio. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.History.Junction
namespace Relay
open Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {i j k m n b : ℕ} {a c δ ζ R : ℝ} {x y : Path A}
open Similarities Flight Detect
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] {S : Similarities A E} {W : Submodule ℝ E}
    {o z : E} {u : Form E} {w : List A}

def evalAt (o : E) (u : Form E) (y : E) := u.1 + u.2 (y-o)

def pull (S : Similarities A E) (o : E) (u : Form E) (w : List A) : Form E :=
  (evalAt o u (points S.f w o),
    u.2.comp (Trip.product S.f w).linear.toLinearMap.toContinuousLinearMap)

section
omit [Countable A] [MeasurableSingletonClass A]

theorem pull_eval (S : Similarities A E) (o : E) (u : Form E) (w : List A) (y : E) :
    evalAt o (pull S o u w) y = evalAt o u (points S.f w y) := by
  change (u.1 + u.2 (points S.f w o-o)) + u.2 ((Trip.product S.f w).linear (y-o)) = _
  rw [S.word_linear,add_assoc,← map_add,add_comm (points S.f w o-o),sub_add_sub_cancel]
  rfl

theorem slope (S : Similarities A E) (o : E) (u : Form E) (w : List A) :
    Trip.factor S.ρ w * ‖u.2‖ ≤ ‖(pull S o u w).2‖ := by
  have hp := Trip.factor_pos S.pos w
  rw [mul_comm,← le_div_iff₀ hp]
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (norm_nonneg _) hp.le)
  intro x
  have h := (pull S o u w).2.le_opNorm (S.unturn w x)
  rw [S.unturn_norm] at h
  change ‖u.2 ((Trip.product S.f w).linear (S.unturn w x))‖ ≤ _ at h
  rw [unturn,map_smul,LinearEquiv.apply_symm_apply,map_smul,norm_smul,Real.norm_of_nonneg hp.le] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm]
  exact h

omit [FiniteDimensional ℝ E] in
theorem ratio_le (S : Similarities A E) (w : List A) : Trip.factor S.ρ w ≤ 1 := by
  simpa only [radius,one_mul] using S.radius_small one_pos w

end

end Relay
end CutOverlaps.History.Junction
end

/-! Uniform conditioning of affine parameters along every prefix whose image stays in the trapping ball. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.History.Junction
namespace Relay
open Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {i j k m n b : ℕ} {a c δ ζ R : ℝ} {x y : Path A}
open Similarities Flight Detect
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] {S : Similarities A E} {W : Submodule ℝ E}
    {o z : E} {u : Form E} {w : List A}

section
omit [Countable A] [MeasurableSingletonClass A]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] in
theorem left (u : Form E) : ‖u.1‖ ≤ ‖u‖ := le_max_left _ _
omit [FiniteDimensional ℝ E] [MeasurableSpace E] in
theorem right (u : Form E) : ‖u.2‖ ≤ ‖u‖ := le_max_right _ _

theorem lower (tr : Trap S o R) (u : Form E) (w : List A) :
    Trip.factor S.ρ w * ‖u‖ ≤ (1+R) * ‖pull S o u w‖ := by
  let v := pull S o u w
  have hp := Trip.factor_pos S.pos w
  have hR := tr.pos
  have hl : Trip.factor S.ρ w * ‖u.2‖ ≤ ‖v‖ := (slope S o u w).trans (right v)
  have hb := tr.base w
  rw [dist_eq_norm] at hb
  have b : ‖u.1‖ ≤ ‖v‖ + ‖u.2‖ * R := by
    have eq : u.1 = v.1 - u.2 (points S.f w o - o) := (add_sub_cancel_right _ _).symm
    conv_lhs => rw [eq]
    exact (norm_sub_le _ _).trans (add_le_add (left _) ((u.2.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hb (norm_nonneg _))))
  change Trip.factor S.ρ w * max ‖u.1‖ ‖u.2‖ ≤ (1+R)*‖v‖
  rw [mul_max_of_nonneg _ _ hp.le]
  refine max_le ((mul_le_mul_of_nonneg_left b hp.le).trans ?_) (hl.trans ?_)
  · rw [mul_add,←mul_assoc,add_mul,one_mul,mul_comm R]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (ratio_le _ _))
      (mul_le_mul_of_nonneg_right hl (zero_le_one.trans hR))
  exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)

theorem pull_kill (st : S.stable p W) (o : E) (cut : ∀ z ∈ Wᗮ, u.2 z = 0)
    (w : List A) : ∀ z ∈ Wᗮ, (pull S o u w).2 z = 0 := by
  intro z hz
  apply cut
  apply (W.mem_orthogonal' _).mpr
  intro y hy
  have h := (W.mem_orthogonal' _).mp hz (S.unturn w y)
    (by rw [S.unturn_mem,fixed_word st];exact hy)
  have t := (S.inverseRotation w).inner_map_map ((Trip.product S.f w).linear z) y
  change inner ℝ (S.unturn w ((Trip.product S.f w).linear z)) (S.unturn w y) = _ at t
  rw [unturn,LinearEquiv.symm_apply_apply,real_inner_smul_left,h,mul_zero] at t
  exact t.symm

end
end Relay
end CutOverlaps.History.Junction
end

/-! Keep a prefix if some finite continuation could still approach the affine zero set. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.History.Junction
namespace Relay
open Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {i j k m n b : ℕ} {a c δ ζ R : ℝ} {x y : Path A}
open Similarities Flight Detect
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] {S : Similarities A E} {W : Submodule ℝ E}
    {o z : E} {u : Form E} {w : List A}

def stays (S : Similarities A E) (o : E) (u : Form E) (δ : ℝ) (w : List A) :=
  ∃ l : List A, ‖evalAt o u (points S.f (w++l) o)‖ < δ * (Trip.factor S.ρ w * ‖u‖)

def lives (S : Similarities A E) (o : E) (u : Form E) (δ : ℝ) (b k : ℕ) :=
  {x | stays S o u δ (chunk (k*b) x)}

omit [FiniteDimensional ℝ E] in
theorem lives_m (S : Similarities A E) (o : E) (u : Form E) (δ : ℝ) (b k : ℕ) :
    MeasurableSet (lives S o u δ b k) := chunk_m _ _

section
omit [Countable A] [MeasurableSingletonClass A] [FiniteDimensional ℝ E]

theorem endures {s : List A} (pd : 0 < δ) (h : stays S o u δ (w++s)) :
    stays S o u δ w := by
  obtain ⟨l,hl⟩ := h
  refine ⟨s++l,?_⟩
  rw [List.append_assoc,S.factor_append] at hl
  exact hl.trans_le (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Trip.factor_pos S.pos _).le
      (ratio_le _ _)) (norm_nonneg _)) pd.le)

theorem lives_before (S : Similarities A E) (o : E) (u : Form E) (δ : ℝ)
    (b k : ℕ) (x y : Path A) (e : block 0 (k*b) x = block 0 (k*b) y) :
    x ∈ lives S o u δ b k → y ∈ lives S o u δ b k := by
  simp only [lives,mem_setOf_eq,chunk_eq,e,imp_self]

theorem lives_less (S : Similarities A E) (o : E) (u : Form E) (pd : 0 < δ) (b k : ℕ) :
    lives S o u δ b (k+1) ⊆ lives S o u δ b k := by
  intro x hx
  rw [lives,mem_setOf_eq,Nat.succ_mul,chunk_add] at hx
  exact endures pd hx

end

end Relay
end CutOverlaps.History.Junction
end

/-! An actual posterior hit rules out all finite continuations of the next observed block. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.History.Junction
namespace Relay
open Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {i j k m n b : ℕ} {a c δ ζ R : ℝ} {x y : Path A}
open Similarities Flight Detect
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] {S : Similarities A E} {W : Submodule ℝ E}
    {o z : E} {u : Form E} {w : List A}

section
omit [Countable A] [MeasurableSingletonClass A]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] in
theorem eval_lip (o : E) (u : Form E) (x y : E) :
    ‖evalAt o u x‖ ≤ ‖evalAt o u y‖ + ‖u‖ * dist x y := by
  have z := (u.2.le_opNorm (x-y)).trans (mul_le_mul_of_nonneg_right (right u) (norm_nonneg _))
  have eq : evalAt o u x - evalAt o u y = u.2 (x-y) := by
    rw [evalAt,evalAt,add_sub_add_left_eq_sub,←map_sub,sub_sub_sub_cancel_right]
  rw [←eq] at z
  rw [dist_eq_norm]
  exact sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans z)

theorem force (tr : Trap S o R) (pd : 0 < δ) (le : δ*(1+R) ≤ c)
    (tiny : Trip.factor S.ρ (chunk b x) * (2*R) ≤ c)
    (h : x ∈ hit S o (pull S o u w) (2*c)) :
    ¬stays S o u δ (w++chunk b x) := by
  intro e
  obtain ⟨l,hl⟩ := e
  let z := pull S o u w
  let y := points S.f (chunk b x ++ l) o
  have near : dist (S.Y x) y ≤ c := by
    rw [S.code.iterate x b,show y = points S.f (chunk b x) (points S.f l o)
      from apply_append _ _ _,S.multiply]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Trip.factor_pos S.pos _).le) tiny
    rw [two_mul]
    exact (dist_triangle _ o _).trans (add_le_add (tr.bound _) ((dist_comm _ _).trans_le (tr.base l)))
  have low : ‖evalAt o z y‖ < c * ‖z‖ := by
    have r := lower tr u w
    rw [List.append_assoc,apply_append w,S.factor_append] at hl
    unfold z y
    rw [pull_eval]
    refine hl.trans_le (le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Trip.factor_pos S.pos w).le
        (ratio_le S _)) (norm_nonneg _)) pd.le) ?_)
    refine (mul_le_mul_of_nonneg_left r pd.le).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right le (norm_nonneg _)
  change 2*c*‖z‖ ≤ ‖evalAt o z (S.Y x)‖ at h
  have high := (eval_lip o z (S.Y x) y).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left near (norm_nonneg _)))
  linarith only [low,h,high]

end
end Relay
end CutOverlaps.History.Junction
end

/-! Compare conditional success with the mass of prefixes which could still survive. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.History.Junction
namespace Relay
open Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {i j k m n b : ℕ} {a c δ ζ R : ℝ} {x y : Path A}
open Similarities Flight Detect
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] {S : Similarities A E} {W : Submodule ℝ E}
    {o z : E} {u : Form E} {w : List A}
variable [BorelSpace E] [Nonempty A]

omit [Nonempty A] [Countable A] in
theorem saved (tr : Trap S o R) (pd : 0 < δ) (le : δ*(1+R) ≤ c)
    (tiny : ∀ x, Trip.factor S.ρ (chunk b x) * (2*R) ≤ c)
    {v : Word A (k*b)}
    (ok : a ≤ outside p v (hit S o (pull S o u (List.ofFn v)) (2*c))) :
    p.μ.real (start v ∩ lives S o u δ b (k+1)) ≤ (1-a)*mass p v := by
  let M := hit S o (pull S o u (List.ofFn v)) (2*c)
  let T := start v ∩ exterior (k*b) ⁻¹' M
  let U := start v ∩ lives S o u δ b (k+1)
  have mt : MeasurableSet T := (letters_m v).inter (exterior_m _ (hit_m _ _ _ _))
  have cost : mass p v * a ≤ p.μ.real T :=
    (mul_le_mul_of_nonneg_left ok (mass_nn _ _)).trans_eq (mass_mul_outside _ _ _)
  have dis : Disjoint U T := by
    apply disjoint_left.mpr
    rintro x ⟨hx,live⟩ ⟨_,good⟩
    have eq : S.Y (exterior (k*b) x) = S.Y (shift (k*b : ℕ) x) :=
      S.causal _ _ (by funext i; simp [exterior,splice])
    have yes : shift (k*b : ℕ) x ∈ M := by
      change exterior (k*b) x ∈ M at good
      simpa only [M,Detect.hit,mem_setOf_eq,eq] using good
    rw [lives,mem_setOf_eq,Nat.succ_mul,chunk_add,chunk_eq x,
      show block 0 (k*b) x = v from hx] at live
    exact force tr pd le (tiny _) yes live
  have bill : p.μ.real U + p.μ.real T ≤ mass p v := by
    rw [← measureReal_union dis mt]
    exact measureReal_mono (union_subset inter_subset_left inter_subset_left)
  change p.μ.real U ≤ _
  linarith only [bill,cost]

end Relay
end CutOverlaps.History.Junction
end

/-! A one-sided word-loss bound uniform in length from the single integrable clock. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.History.Junction
namespace Relay
open Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {i j k m n b : ℕ} {a c δ ζ R : ℝ} {x y : Path A}
open Similarities Flight Detect
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] {S : Similarities A E} {W : Submodule ℝ E}
    {o z : E} {u : Form E} {w : List A}

omit [Countable A] [MeasurableSingletonClass A] [FiniteDimensional ℝ E] in
theorem front_nn (S : Similarities A E) (n : ℕ) (x : Path A) : 0 ≤ front S n x :=
  neg_nonneg.mpr (Real.log_nonpos (Trip.factor_pos S.pos _).le (ratio_le _ _))

omit [FiniteDimensional ℝ E] in
theorem modest (d : IntegrableWords p S) (pz : 0 < ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, p.μ.real {x | C*n < front S n x} ≤ ζ := by
  let r := ∫ x, S.loss x ∂p.μ
  have rp : 0 ≤ r := integral_nonneg (fun x => (S.loss_pos x).le)
  let C := (r+1)/ζ
  have cp : 0 < C := by unfold C; positivity
  refine ⟨C,cp,fun n => ?_⟩
  by_cases hn : n = 0
  · simp [hn,front,spanCost,Trip.factor,chunk,pz.le]
  have pn := Nat.pos_of_ne_zero hn
  have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr pn
  let T := {x | C*n < front S n x}
  have mt : MeasurableSet T := measurableSet_lt measurable_const (front_m _ _)
  have eq := Average.average_integral p.erg.toMeasurePreserving S.loss_m d.clock n pn
  have le : C * p.μ.real T ≤ r := by
    rw [←bit_mass p mt,←integral_const_mul]
    unfold r
    rw [←eq]
    apply integral_mono ((unit_int (bit_m mt) (bit_abs _)).const_mul _)
      (Average.int_avg p.erg.toMeasurePreserving d.clock n)
    intro x
    change C * bit T x ≤ Drift.total (shift 1) S.loss n x / n
    rw [← IntegrableWords.word_loss]
    by_cases h : x ∈ T
    · rw [bit,indicator_of_mem h,Pi.one_apply,mul_one]
      exact (le_div_iff₀ pos).mpr (le_of_lt h)
    rw [bit,indicator_of_notMem h,mul_zero]
    exact div_nonneg (front_nn S n x) pos.le
  refine le_of_mul_le_mul_left (le.trans ?_) cp
  rw [show C * ζ = r+1 from div_mul_cancel₀ _ pz.ne']
  linarith

end Relay
end CutOverlaps.History.Junction
end

/-! Select the probe length and the eligible prefixes once for the entire family of affine maps. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.History.Junction
namespace Relay
open Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {i j k m n b : ℕ} {a c δ ζ R : ℝ} {x y : Path A}
open Similarities Flight Detect
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] {S : Similarities A E} {W : Submodule ℝ E}
    {o z : E} {u : Form E} {w : List A}
variable [BorelSpace E] [Nonempty A]

theorem prepare (d : IntegrableWords p S) (po : o ∈ S.carrier p) (pz : 0 < ζ) :
    ∃ (b : ℕ) (δ a : ℝ) (B : ∀ i : ℕ, Set (Word A (i*b))), 0 < b ∧ 0 < δ ∧ 0 < a ∧
      (∀ i, p.μ.real (miss B i) ≤ ζ) ∧
      ∀ u : Form E, (∀ z ∈ (S.carrier p).directionᗮ, u.2 z = 0) →
        Game p B (lives S o u δ b) a := by
  obtain ⟨R,tr⟩ := trap d o
  have pr : 0 < R := zero_lt_one.trans_le tr.pos
  obtain ⟨c,a,pc,pa,hit⟩ := d.probes po pz
  obtain ⟨r,rp,rs,bound⟩ := d.uniform
  obtain ⟨b,tiny,bp⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one rp.le rs).const_mul
      (2*R)).eventually (gt_mem_nhds (show 2*R*0 < c by simpa using pc)) |>.and
    (eventually_gt_atTop 0)).exists
  have small (x : Path A) : Trip.factor S.ρ (chunk b x) * (2*R) ≤ c := by
    have s := S.radius_exp (show 0 < 2*R by positivity) bound (chunk b x)
    rw [radius,length_chunk,mul_comm (2*R)] at s
    exact s.trans tiny.le
  choose B cost good using fun i : ℕ => hit (i*b)
  let δ := c/(1+R)
  have pd : 0 < δ := by unfold δ; positivity
  have le : δ*(1+R) ≤ c := (div_mul_cancel₀ _ (by positivity : (1+R) ≠ 0)).le
  refine ⟨b,δ,a,B,bp,pd,pa,cost,fun u kill => ⟨lives_m S o u δ b,lives_before S o u δ b,?_,?_⟩⟩
  · exact lives_less S o u pd b
  intro k v hv
  apply saved tr pd le small
  exact good k v hv _ _ (pull_kill d.carrier_stable o kill (List.ofFn v))

end Relay
end CutOverlaps.History.Junction
end

/-! A linear number of whole probes fits within an arbitrarily small logarithmic budget. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.History.Junction
namespace Relay
open Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {i j k m n b : ℕ} {a c δ ζ R : ℝ} {x y : Path A}

theorem lengths {γ C : ℝ} (pg : 0 < γ) (pd : 0 < δ)
    (pa : 0 < a) (b : ℕ) :
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ h : ℕ in atTop, ∃ k : ℕ, 0 < k ∧ k*b ≤ h ∧
      Real.exp (-(γ*h)) ≤ δ * Real.exp (-(C*(k*b:ℕ))) ∧
      Real.exp (-(Real.log (1+a)*(k/2))) ≤ Real.exp (-(α*h)) := by
  obtain ⟨N,hi⟩ := exists_nat_gt (max (b:ℝ) (2*C*b/γ))
  have Nbig : b < N := Nat.cast_lt.mp (lt_of_le_of_lt (le_max_left _ _) hi)
  have cap := (div_lt_iff₀ pg).mp (lt_of_le_of_lt (le_max_right _ _) hi)
  have pN := Nat.zero_lt_of_lt Nbig
  have pN' : 0 < (N:ℝ) := Nat.cast_pos.mpr pN
  have pl : 0 < Real.log (1+a) := Real.log_pos (by linarith)
  refine ⟨Real.log (1+a)/(4*N),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (-2*Real.log δ/γ))]
    with h large late
  let k := h/N
  have pk : 0 < k := Nat.div_pos large pN
  have room : k*N ≤ h := Nat.div_mul_le_self h N
  have many : h ≤ 2*k*N := by
    have next : h < (k+1)*N := (Nat.div_lt_iff_lt_mul pN).mp (Nat.lt_succ_self k)
    exact next.le.trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨k,pk,(Nat.mul_le_mul_left k Nbig.le).trans room,?_,?_⟩
  · change -2*Real.log δ/γ ≤ h at late
    have tiny := (div_le_iff₀ pg).mp late
    have r : (k:ℝ)*N ≤ h := by exact_mod_cast room
    conv_rhs => lhs; rw [← Real.exp_log pd]
    rw [←Real.exp_add,Real.exp_le_exp,Nat.cast_mul]
    linarith only [tiny,mul_le_mul_of_nonneg_left r pg.le,
      mul_le_mul_of_nonneg_right cap.le (Nat.cast_nonneg (α := ℝ) k)]
  have m : (h:ℝ) ≤ 2*k*N := by exact_mod_cast many
  rw [Real.exp_le_exp,neg_le_neg_iff,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left m pl.le]

end Relay
end CutOverlaps.History.Junction
end

/-! Outside one common set, each fixed affine displacement misses an exponentially small tube with exponential probability. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.History.Junction
namespace Relay
open Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {p : Law A} {i j k m n b : ℕ} {a c δ ζ R : ℝ} {x y : Path A}
open Similarities Flight Detect
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] {S : Similarities A E} {W : Submodule ℝ E}
    {o z : E} {u : Form E} {w : List A}
variable [BorelSpace E] [Nonempty A]

def missForm (S : Similarities A E) (o : E) (u : Form E) (g : ℕ) (r : ℝ) :=
  {x | ‖evalAt o u (points S.f (chunk g x) o)‖ < r * ‖u‖}

omit [Nonempty A] [BorelSpace E] [Countable A] [MeasurableSingletonClass A] [FiniteDimensional ℝ E] in
theorem included {g : ℕ} {r C : ℝ} (pd : 0 < δ) (le : k*b ≤ g)
    (small : r ≤ δ * Real.exp (-(C*(k*b:ℕ)))) (loss : front S (k*b) x ≤ C*(k*b:ℕ))
    (bad : x ∈ missForm S o u g r) : x ∈ lives S o u δ b k := by
  have price : Real.exp (-(C*(k*b:ℕ))) ≤ Trip.factor S.ρ (chunk (k*b) x) := by
    rw [←Real.le_log_iff_exp_le (Trip.factor_pos S.pos _)]
    unfold front spanCost at loss
    linarith only [loss]
  have bound := small.trans (mul_le_mul_of_nonneg_left price pd.le)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  refine ⟨chunk j (shift (k*b:ℕ) x),?_⟩
  rw [←chunk_add,←mul_assoc]
  exact lt_of_lt_of_le bad (mul_le_mul_of_nonneg_right bound (norm_nonneg _))

theorem probes (d : IntegrableWords p S) (po : o ∈ S.carrier p) (pz : 0 < ζ)
    {γ : ℝ} (pg : 0 < γ) :
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ h : ℕ in atTop, ∃ D : Set (Path A), MeasurableSet D ∧
      p.μ.real Dᶜ ≤ ζ ∧ ∀ g ≥ h, ∀ u : Form E, (∀ z ∈ (S.carrier p).directionᗮ, u.2 z = 0) →
      p.μ.real (D ∩ missForm S o u g (Real.exp (-(γ*h)))) ≤ Real.exp (-(α*h)) := by
  obtain ⟨b,δ,a,B,_,pd,pa,cost,ok⟩ := prepare d po (by positivity : 0 < ζ/4)
  obtain ⟨C,_,loss⟩ := modest d (by positivity : 0 < ζ/2)
  obtain ⟨α,pα,rate⟩ := lengths (C := C) pg pd pa b
  refine ⟨α,pα,?_⟩
  filter_upwards [rate] with h step
  obtain ⟨k,pk,room,small,cap⟩ := step
  let T := {x | front S (k*b) x ≤ C*(k*b:ℕ)}
  have m : MeasurableSet T := measurableSet_le (front_m S _) measurable_const
  refine ⟨T ∩ enough B k,m.inter (enough_m B k),?_,fun g hg u cut => ?_⟩
  · have hb : p.μ.real Tᶜ ≤ ζ/2 := by
      simpa only [T,compl_setOf,not_le] using loss (k*b)
    rw [compl_inter]
    exact (measureReal_union_le _ _).trans
      ((add_le_add hb (enough_high cost k pk)).trans_eq (by ring))
  refine le_trans ?_ ((survival (ok u cut) pa k).trans cap)
  exact measureReal_mono (fun x hx => ⟨included pd (room.trans hg) small hx.1.1 hx.2,hx.1.2⟩)

end Relay
end CutOverlaps.History.Junction
end
