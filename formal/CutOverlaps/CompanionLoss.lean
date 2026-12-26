import CutOverlaps.CompanionDecoder
import CutOverlaps.Flags
import CutOverlaps.HistoryIdentity
import CutOverlaps.Removal
import CutOverlaps.RotationBudget
import CutOverlaps.StepInterval

/-! A local exchange preserving the coarse cell costs at least one bit on its support. No independence of the exchanges is needed. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Renewal

open Cells

private theorem charge {u v : ℝ} (p : 0 ≤ u) (h : 2*u ≤ v) :
    u ≤ u * (bits u - bits v) := by
  rcases p.eq_or_lt with rfl | pos
  · simp
  refine le_mul_of_one_le_right pos.le ?_
  have lg := Real.log_le_log (by positivity : 0 < 2*u) h
  rw [Real.log_mul (by norm_num) pos.ne'] at lg
  rw [bits,bits,←sub_div,le_div_iff₀ log_two_pos]
  linarith only [lg]

/-- Exchange within each coarse row. The observed label need not identify
the event itself. A local change that is the identity off the event suffices. -/
theorem exchange {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} {B : Set X} {L C : Cells X} (inv : MeasurePreserving T μ μ)
    (event : MeasurableSet B) (off : ∀ x ∉ B, T x = x)
    (same : ∀ x, T x ∈ C.atPoint x) (different : ∀ x ∈ B, T x ∉ L.atPoint x) :
    μ.real B ≤ entropy μ univ L C := by
  have cost := entropy_mono μ MeasurableSet.univ L (fst C (flag B event))
  rw [flag_split μ event] at cost
  refine le_trans ?_ ((le_add_of_nonneg_right (entropy_nonneg μ event.compl L C)).trans cost)
  rw [entropy,C.integral_sum μ event (score_integrable μ B L C)]
  refine (C.mass_sum μ event).symm.trans_le ?_
  refine Finset.sum_le_sum fun U hu => ?_
  rw [own_row μ L C event hu]
  have m := event.inter (C.part_meas hu)
  refine (L.mass_sum μ m).symm.trans_le ?_
  refine Finset.sum_le_sum fun V hv => charge measureReal_nonneg ?_
  let A := (B ∩ U) ∩ V
  have mA : MeasurableSet A := m.inter (L.part_meas hv)
  have d : Disjoint A (T ⁻¹' A) := by
    refine disjoint_left.mpr fun x hx ht => different x hx.1.1 ?_
    rw [L.eq_of_mem hv hx.2]
    exact ht.2
  have sub : A ∪ T ⁻¹' A ⊆ B ∩ U := by
    rintro x (hx | hx)
    · exact hx.1
    have mem : T x ∈ A := hx
    have hb : x ∈ B := by
      by_contra hn
      rw [off x hn] at mem
      exact hn mem.1.1
    have e : C.atPoint x = U := (C.stable (same x)).symm.trans (C.eq_of_mem hu mem.1.2)
    exact ⟨hb,e ▸ C.mem x⟩
  have u := measureReal_mono (μ := μ) sub
  rw [measureReal_union' d mA,inv.measureReal_preimage mA.nullMeasurableSet,←two_mul] at u
  exact u

theorem known {X : Type*} [MeasurableSpace X] (μ : Measure X) {L C : Cells X}
    (reads : C.refines L) : entropy μ univ L C = 0 := by
  have e (x) : (C.pair L).atPoint x = C.atPoint x := inter_eq_left.mpr (reads x)
  simp only [entropy,score,pointCost,e,sub_self,integral_zero]

end CutOverlaps.Renewal
end

/-! Transport an exchange to any site. The product and the spelling strictly before a position read its bit, with the marker assigned value false. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Renewal

local notation "Sym" => Bool ⊕ Bool
local notation "Tape" => Path (Bool ⊕ Bool)
local notation "Base" => Bool ⊕ Unit

open Line Components

open Cells
variable {x y : Tape} {j n k : ℕ}

def move (T : Tape → Tape) (j : ℕ) : Tape → Tape :=
  shift (-(j:ℤ)) ∘ T ∘ shift j

theorem move_off {T : Tape → Tape} (h : T (shift j x) = shift j x) :
    move T j x = x := by
  funext k
  simp [move,h,shift,add_assoc]

theorem move_value (T : Tape → Tape) (j : ℕ) (x : Tape) :
    move T j x j = T (shift j x) 0 := by
  simp [move,shift]

theorem move_before {T : Tape → Tape} (j : ℕ) (x : Tape)
    (off : ∀ z i, i < (0:ℤ) → T z i = z i) :
    move T j x ∈ (words (Bool ⊕ Bool) j).atPoint x := by
  change block 0 j (move T j x) = block 0 j x
  funext i
  simp only [block,move,Function.comp_apply,Nat.cast_zero,zero_add,shift]
  rw [off _ _ (by omega)]
  simp [shift,add_assoc]

theorem exchange_at (p : Process (Bool ⊕ Bool)) (j : ℕ)
    {T : Tape → Tape} {B : Set Tape} {L C : Cells Tape} (meas : Measurable T)
    (inv : p.law.map T = p.law) (event : MeasurableSet B)
    (off : ∀ x ∉ B, T x = x)
    (same : ∀ x, move T j x ∈ C.atPoint x)
    (different : ∀ x, shift j x ∈ B → move T j x ∉ L.atPoint x) :
    p.law.real B ≤ entropy p.law univ L C := by
  have step (b) : MeasurePreserving (shift b) p.law p.law := ⟨measurable_shift _,p.stationary _⟩
  have base : MeasurePreserving T p.law p.law := ⟨meas,inv⟩
  have here : MeasurePreserving (move T j) p.law p.law :=
    (step _).comp (base.comp (step _))
  rw [←(step j).measureReal_preimage event.nullMeasurableSet]
  exact exchange here (event.preimage (measurable_shift _))
    (fun x hx => move_off (off _ hx)) same different

def slot (j : ℕ) : Cells Tape :=
  byLabel (fun x : Tape => bit (x j))
    (fun _ => measurableSet_eq_fun
      ((measurable_of_countable bit).comp (measurable_pi_apply _)) measurable_const)
    (finite_univ.subset (subset_univ _))

theorem entry (lt : j < n) (same : x ∈ (words (Bool ⊕ Bool) n).atPoint y) : x j = y j := by
  change block 0 n x = block 0 n y at same
  simpa only [block,Nat.cast_zero,zero_add] using congrFun same ⟨j,lt⟩

theorem nested (le : j ≤ n) : (words (Bool ⊕ Bool) n).refines (words (Bool ⊕ Bool) j) :=
  fun _ _ h => shorter_prefix le h

theorem prefix_expansion (lt : j < n) (x : Tape) :
    ∃ w, expanded n x = expanded j x ++ (replace (x j) ++ w) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases (Nat.lt_succ_iff.mp lt).eq_or_lt with rfl | h
    · exact ⟨[],by rw [expanded,List.append_nil]⟩
    obtain ⟨w,hw⟩ := ih h
    exact ⟨w ++ replace (x n),by simp only [expanded,hw,List.append_assoc]⟩

private theorem strip_bit (a b : Sym) (u v : List Base)
    (eq : replace a ++ u = replace b ++ v) : bit a = bit b := by
  have first := congrArg List.head? eq
  rcases a with ⟨_ | _⟩ | ⟨_ | _⟩ <;>
    rcases b with ⟨_ | _⟩ | ⟨_ | _⟩ <;> simp_all [bit,replace]

theorem reads_slot (lt : j < n) :
    ((words (Bool ⊕ Bool) j).pair (products n)).refines (slot j) := by
  intro y x h
  obtain ⟨u,hu⟩ := prefix_expansion lt x
  obtain ⟨v,hv⟩ := prefix_expansion lt y
  have pre := (products_iff j x y).mp (spelling j _ h.1)
  have same := (products_iff n x y).mp h.2
  rw [hu,hv,pre] at same
  exact strip_bit _ _ u v (List.append_cancel_left same)

end CutOverlaps.Renewal
end

/-! A solitary bit is visible to the product after the preceding spelling. An adjacent mixed pair of markers has invisible order. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Renewal

local notation "Sym" => Bool ⊕ Bool
local notation "Tape" => Path (Bool ⊕ Bool)
local notation "Base" => Bool ⊕ Unit

open Line Components

open Cells
variable {x y : Tape} {j n k : ℕ}

theorem solitary_bit (p : Process (Bool ⊕ Bool)) (inv : p.law.map flip = p.law) (j : ℕ) :
    p.law.real {x | solitary x} ≤ entropy p.law univ (slot j) (words (Bool ⊕ Bool) j) := by
  refine exchange_at p j flip_measurable inv solitary_measurable
    (fun _ h => flip_fixed h) (fun x => move_before j x (fun z _ hi => flip_off z hi.ne)) ?_
  intro x h
  change bit (move flip j x j) ≠ bit (x j)
  rw [move_value,flip_zero h]
  simp [bit,shift]

theorem mixed_site (h : mixed (shift j x)) :
    move swap j x j = x (j+1:ℕ) ∧ move swap j x (j+1:ℕ) = x j ∧ x j ≠ x (j+1:ℕ) := by
  obtain ⟨v,hv,hu⟩ := h
  have event : mixed (shift j x) := ⟨v,hv,hu⟩
  have one : shift j x 1 = x (↑(j+1:ℕ)) := by simp [shift,add_comm]
  have zero : shift j x 0 = x j := by simp [shift]
  refine ⟨(move_value swap j x).trans ((swap_zero event).trans one),?_,?_⟩
  · change swap (shift j x) ((↑(j+1:ℕ):ℤ) + -(j:ℤ)) = _
    rw [show (↑(j+1:ℕ):ℤ) + -(j:ℤ) = 1 by omega,swap_one event,zero]
  rw [←zero,←one,hv,hu]
  cases v <;> simp

theorem swap_before (j : ℕ) (x : Tape) :
    move swap j x ∈ (words (Bool ⊕ Bool) j).atPoint x :=
  move_before j x (fun z _ hi => swap_off z hi.ne (by omega))

theorem swap_after (l : j+2 ≤ k) (x : Tape) : move swap j x k = x k := by
  change swap (shift j x) ((k:ℤ) + -(j:ℤ)) = _
  rw [swap_off _ (by omega) (by omega)]
  simp [shift,add_assoc]

theorem marker_product (l : j+2 ≤ n) (x : Tape) :
    move swap j x ∈ (products n).atPoint x := by
  by_cases event : mixed (shift j x)
  · rw [products_iff]
    induction n, l using Nat.le_induction with
    | base =>
      obtain ⟨e,f,_⟩ := mixed_site event
      have pre := (products_iff j _ _).mp (spelling j _ (swap_before j x))
      obtain ⟨a,h0,h1⟩ := event
      rw [show shift j x 0 = x j by simp [shift]] at h0
      rw [show shift j x 1 = x (↑(j+1:ℕ)) by simp [shift,add_comm]] at h1
      simp only [expanded,pre,e,f,h0,h1,List.append_assoc]
      cases a <;> rfl
    | succ k lk ih =>
      rw [expanded,expanded,ih,swap_after lk]
  rw [move_off (swap_fixed event)]
  exact (products n).mem x

theorem mixed_order (p : Process (Bool ⊕ Bool)) (inv : p.law.map swap = p.law)
    (l : j+2 ≤ n) :
    p.law.real {x | mixed x} ≤ entropy p.law univ (words (Bool ⊕ Bool) (j+2))
      ((products n).pair (words (Bool ⊕ Bool) j)) := by
  refine exchange_at p j swap_measurable inv mixed_measurable
    (fun _ h => swap_fixed h) (fun x => ⟨marker_product l x,swap_before j x⟩) ?_
  intro x h eq
  obtain ⟨e,_,d⟩ := mixed_site h
  exact d ((entry (by omega : j < j+2) eq).symm.trans e)

end CutOverlaps.Renewal
end

/-! Finite word estimates obtained by summing the one-site exchange inequalities along the spelling filtration. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Renewal

local notation "Sym" => Bool ⊕ Bool
local notation "Tape" => Path (Bool ⊕ Bool)
local notation "Base" => Bool ⊕ Unit

open Line Components

open Cells
variable {x y : Tape} {j n k : ℕ}

variable (p : Process (Bool ⊕ Bool))

theorem visible_bits (inv : p.law.map flip = p.law) (n : ℕ) :
    (n:ℝ) * p.law.real {x | solitary x} ≤ entropyOf p (products n) := by
  let F (j : ℕ) := entropy p.law univ (products n) (words (Bool ⊕ Bool) j)
  have dec (j : ℕ) (h : j < n) : p.law.real {x | solitary x} ≤ F j - F (j+1) := by
    have read : (words (Bool ⊕ Bool) (j+1)).refines (slot j) :=
      fun _ _ he => congrArg bit (entry (Nat.lt_succ_self j) he)
    have g := gain p.law MeasurableSet.univ (slot j) (words (Bool ⊕ Bool) j)
      (products n) _ (nested (Nat.le_succ j)) read
    rw [known p.law (reads_slot h),zero_add] at g
    exact (solitary_bit p inv j).trans g
  have bound (k : ℕ) (le : k ≤ n) : k * p.law.real {x | solitary x} ≤ F 0 - F k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [dec k le,ih (Nat.le_of_succ_le le)]
  have nn : 0 ≤ F n := entropy_nonneg p.law MeasurableSet.univ _ _
  exact (bound n le_rfl).trans ((sub_le_self _ nn).trans (conditional_le p _ _))

theorem invisible_orders (inv : p.law.map swap = p.law) (n : ℕ) :
    ((n/2:ℕ):ℝ) * p.law.real {x | mixed x} ≤
      entropy p.law univ (words (Bool ⊕ Bool) n) (products n) := by
  let F (j : ℕ) := entropy p.law univ (words (Bool ⊕ Bool) j) (products n)
  have inc (j : ℕ) (h : j+2 ≤ n) : F j + p.law.real {x | mixed x} ≤ F (j+2) := by
    have g := balance p.law univ (words (Bool ⊕ Bool) j) (products n)
      (words (Bool ⊕ Bool) (j+2))
    rw [known p.law ((snd _ _).trans (nested (show j ≤ j+2 by omega))),add_zero] at g
    exact (add_le_add le_rfl (mixed_order p inv h)).trans_eq g
  have bound (k : ℕ) (le : 2*k ≤ n) : k * p.law.real {x | mixed x} ≤ F (2*k) := by
    induction k with
    | zero =>
      simp only [Nat.cast_zero,zero_mul]
      exact entropy_nonneg p.law MeasurableSet.univ _ _
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul,Nat.mul_succ]
      rw [Nat.mul_succ] at le
      exact (add_le_add (ih (by omega)) le_rfl).trans (inc _ le)
  have l : 2*(n/2) ≤ n := by omega
  have e := balance p.law univ (words (Bool ⊕ Bool) (2*(n/2))) (products n)
    (words (Bool ⊕ Bool) n)
  rw [known p.law ((snd _ _).trans (nested l)),add_zero] at e
  exact (bound _ l).trans ((le_add_of_nonneg_right
    (entropy_nonneg p.law MeasurableSet.univ _ _)).trans_eq e)

theorem finite_loss (inv : p.law.map swap = p.law) (n : ℕ) :
    entropyOf p (products n) + ((n/2:ℕ):ℝ) * p.law.real {x | mixed x} ≤
      entropyOf p (words (Bool ⊕ Bool) n) := by
  have e := swap_cost p (products n) (words (Bool ⊕ Bool) n)
  rw [known p.law (spelling n),add_zero] at e
  exact (add_le_add le_rfl (invisible_orders p inv n)).trans_eq e

end CutOverlaps.Renewal
end

/-! The two exchange probabilities bound the true map entropy rate. Neither argument conditions the stationary source on independent blocks. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Renewal

local notation "Sym" => Bool ⊕ Bool
local notation "Tape" => Path (Bool ⊕ Bool)
local notation "Base" => Bool ⊕ Unit

open Line Components

open Cells Information Filter Topology

variable (p : Process (Bool ⊕ Bool))

theorem source_at_most : sourceRate p ≤ 2 := by
  refine (ciInf_le (ordinary_below p) 0).trans ?_
  have b := Dictionary.MetricCode.spelling_cost p.law
    (show (words (Bool ⊕ Bool) 1).refines (words (Bool ⊕ Bool) 1) from fun _ => Subset.rfl)
    (Grid.past (Bool ⊕ Bool) 0)
  have card : (Fintype.card (Bool ⊕ Bool) : ℝ) = 2^2 := by
    simp [Fintype.card_sum]
    norm_num
  rw [card,Real.log_pow,probReal_univ,Nat.cast_one,one_mul,one_mul,
    mul_div_cancel_right₀ _ log_two_pos.ne'] at b
  norm_num only [Nat.cast_ofNat] at b
  exact b

theorem slope_bound (pos : 0 < exponent maps p) : 2 ≤ exponent maps p := by
  let value := fun x : Tape => bits |deriv (maps (x 0)) (point maps (shift 1 x))|
  have it : Integrable value p.law := by
    by_contra h
    exact pos.ne' (integral_undef h)
  have l (x : Tape) : 2 ≤ value x := by
    obtain ⟨u,v⟩ := maps_slope (x 0) (point_mem (shift 1 x))
    unfold value bits
    rw [abs_of_pos u,le_div_iff₀ log_two_pos]
    have a := Real.log_le_log u v
    rw [show (1:ℝ)/4 = (2^2:ℝ)⁻¹ by norm_num,Real.log_inv,Real.log_pow] at a
    norm_num at a
    linarith only [a]
  have low := integral_mono (integrable_const (2:ℝ)) it l
  simpa only [integral_const,probReal_univ,one_smul] using low

theorem lower_rate {R : ℝ} (inv : p.law.map flip = p.law)
    (lim : Tendsto (fun n : ℕ => entropyOf p (products n) / n) atTop (𝓝 R)) :
    p.law.real {x | solitary x} ≤ R := by
  refine ge_of_tendsto lim ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n pn
  rw [le_div_iff₀ (by positivity : (0:ℝ) < n),mul_comm]
  exact visible_bits p inv n

theorem upper_rate {R : ℝ} (inv : p.law.map swap = p.law)
    (lim : Tendsto (fun n : ℕ => entropyOf p (products n) / n) atTop (𝓝 R)) :
    R + p.law.real {x | mixed x}/2 ≤ sourceRate p := by
  have grows : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    exact tendsto_atTop_mono (f:=fun n : ℕ => n) (fun n => show n ≤ 2*n by omega) tendsto_id
  refine le_of_tendsto_of_tendsto ((lim.comp grows).add_const _) ((ordinary_rate p).comp grows) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n pn
  have a := finite_loss p inv (2*n)
  rw [show 2*n/2 = n by omega] at a
  simp only [Function.comp_apply]
  have d : (0:ℝ) < (↑(2*n:ℕ):ℝ) := by positivity
  rw [le_div_iff₀ d,add_mul,div_mul_cancel₀ _ d.ne']
  push_cast
  linarith only [a]

end CutOverlaps.Renewal
end

/-! Strict entropy loss for the four-symbol interval measure under the stationary law. The conclusion is in the original coordinate and uses the true product cells. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Renewal

local notation "Sym" => Bool ⊕ Bool
local notation "Tape" => Path (Bool ⊕ Bool)
local notation "Base" => Bool ⊕ Unit

open Line Components

open Cells Information Filter Topology

/-- All rates are in bits. The finite inequalities include odd lengths and the empty word. -/
structure Result (p : Process (Bool ⊕ Bool)) (p₀ p₁ m : ℝ) : Prop where
  analytic : Interval maps
  separate : ¬ ∃ x ∈ Line.segment, ∀ a, maps a x = x
  nonlinear : ¬ Nonempty (Chart maps)
  visible : ∀ n : ℕ, n * (p₁/m) ≤ entropyOf p (products n)
  hidden : ∀ n : ℕ, ((n/2:ℕ):ℝ) * (p₀/(2*m)) ≤
    entropy p.law univ (words (Bool ⊕ Bool) n) (products n)
  lyapunov : 2 ≤ exponent maps p
  source : sourceRate p ≤ 2
  word_limit : Tendsto (fun n : ℕ => entropyOf p (words (Bool ⊕ Bool) n) / n)
    atTop (𝓝 (sourceRate p))
  dimension : ∃ R : ℝ, Tendsto (fun n : ℕ => entropyOf p (products n) / n) atTop (𝓝 R) ∧
    0 < R ∧ p₁/m ≤ R ∧ R ≤ sourceRate p - p₀/(4*m) ∧
    Ball.Hausdorff (p.law.map (point maps)) (R / exponent maps p) ∧
    R / exponent maps p < sourceRate p / exponent maps p ∧
    sourceRate p / exponent maps p ≤ 1

theorem example_dimension (p : Process (Bool ⊕ Bool)) (hp : p.Positive)
    (f : p.law.map flip = p.law) (s : p.law.map swap = p.law) {p₀ p₁ m : ℝ}
    (a : 0 < p₀) (b : 0 < p₁) (c : 0 < m)
    (single : p.law.real {x | solitary x} = p₁/m)
    (pair : p.law.real {x | mixed x} = p₀/(2*m)) :
    Result p p₀ p₁ m := by
  obtain ⟨_,_,chi,R,lim,dim⟩ := maps_interval.stationary maps_moves p hp
  have lower := lower_rate p f lim
  have upper := upper_rate p s lim
  rw [single] at lower
  rw [pair,show p₀/(2*m)/2 = p₀/(4*m) by ring] at upper
  have lt : R < sourceRate p := lt_of_lt_of_le
    (lt_add_of_pos_right R (by positivity)) upper
  have cap : sourceRate p / exponent maps p ≤ 1 :=
    (div_le_one chi).mpr ((source_at_most p).trans (slope_bound p chi))
  have loss := div_lt_div_of_pos_right lt chi
  rw [min_eq_right (loss.le.trans cap)] at dim
  refine ⟨maps_interval,maps_moves,no_chart,?_,?_,slope_bound p chi,source_at_most p,
    ordinary_rate p,R,lim,(div_pos b c).trans_le lower,lower,
    (le_sub_iff_add_le.mpr upper),dim,loss,cap⟩
  · intro n
    rw [←single]
    exact visible_bits p f n
  intro n
  rw [←pair]
  exact invisible_orders p s n

end CutOverlaps.Renewal
end
