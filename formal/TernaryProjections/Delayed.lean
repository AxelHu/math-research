import TernaryProjections.Competition

/-!
# Arbitrarily late switches for one planar system

Only the line used as the base varies. The alphabet consists of two
independent fair bits, the contraction is 1/3 and the maps are fixed.
See `Delayed.late_switch` for the precise block entropy and the threshold,
and `Delayed.indistinguishable` for a second direction with identical
collision partitions on a prescribed finite prefix.
-/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module Cells
namespace Orient
open Orbit CompactTurn Cone

namespace Competition

namespace Delayed
open Dyadic Line

/-! ## Entropy after re-pairing uniform bits -/

def charge (f : Digit → ℕ) (a : Digit) : ℝ :=
  ∑ b, if f b = f a then (1:ℝ)/4 else 0

def expense (f : Digit → ℕ) := ∑ a, (1/4 : ℝ) * CutOverlaps.bits (charge f a)

theorem charge_pos (f : Digit → ℕ) (a : Digit) : 0 < charge f a := by
  unfold charge
  exact Finset.sum_pos' (fun _ _ => by split <;> norm_num)
    ⟨a,Finset.mem_univ _,by simp⟩

theorem four (h : Digit → ℝ) :
    ∑ a, h a = h ![0,0] + h ![0,1] + (h ![1,0] + h ![1,1]) := by
  rw [← (finTwoArrowEquiv Bit).symm.sum_comp h, Fintype.sum_prod_type]
  simp only [Bit,Fin.sum_univ_two]
  rfl

def merge (a : Digit) : ℕ := (a 0).val + (a 1).val

theorem bits_quarter : CutOverlaps.bits (1/4) = 2 := by
  rw [CutOverlaps.bits,one_div,Real.log_inv,neg_neg,show (4 : ℝ) = 2^2 by norm_num,
    Real.log_pow,mul_div_cancel_right₀ _ log_two_pos.ne']
  norm_num

theorem bits_half : CutOverlaps.bits (1/2) = 1 := by
  rw [CutOverlaps.bits,one_div,Real.log_inv,neg_neg,div_self log_two_pos.ne']

theorem merge_cost : expense merge = 3/2 := by
  have a : charge merge ![0,0] = 1/4 := by rw [charge,four]; norm_num [merge,Bit]
  have b : charge merge ![0,1] = 1/2 := by rw [charge,four]; norm_num [merge,Bit]
  have c : charge merge ![1,0] = 1/2 := by rw [charge,four]; norm_num [merge,Bit]
  have d : charge merge ![1,1] = 1/4 := by rw [charge,four]; norm_num [merge,Bit]
  rw [expense,four,a,b,c,d,bits_quarter,bits_half]
  norm_num

theorem retain_cost : expense Corners.digit = 2 := by
  have h (a : Digit) : charge Corners.digit a = 1/4 := by
    have j : Function.Injective Corners.digit := fun u v e =>
      Corners.inj (by simp only [Corners.ratio,e])
    simp [charge,j.eq_iff]
  simp only [expense,h,bits_quarter]
  rw [four]
  norm_num

section Entropy

variable {n : ℕ}

theorem word_mass (w : Word Digit n) : Iid.weight coin w = (1/4:ℝ)^n := by
  simp [Iid.weight,mass]

theorem probabilities (σ : Equiv.Perm (Word Digit n)) (f : Fin n → Digit → ℕ)
    (R : Cells (Path Digit))
    (h : ∀ x y, y ∈ R.atPoint x ↔
      ∀ i, f i (σ (block 0 n y) i) = f i (σ (block 0 n x) i)) (x : Path Digit) :
    source.law.real (R.atPoint x) = ∏ i, charge (f i) (σ (block 0 n x) i) := by
  let same := fun w : Word Digit n => ∀ i, f i (w i) = f i (σ (block 0 n x) i)
  let D := Finset.univ.filter (fun w => same (σ w))
  have e : R.atPoint x = {y | block 0 n y ∈ D} := by
    ext y
    simp [D,same,h]
  have prob (w : Word Digit n) : wordProb source w = (1/4:ℝ)^n :=
    (Iid.probability coin w).trans (word_mass w)
  rw [e,←mass_words source]
  unfold D
  rw [Finset.sum_filter]
  simp only [prob,charge,Fintype.prod_sum]
  refine Fintype.sum_equiv σ _ _ ?_
  intro w
  rw [Finset.prod_ite_zero]
  simp [same]

theorem marginal (i : Fin n) (f : Digit → ℝ) :
    ∑ w : Word Digit n, (1/4 : ℝ)^n * f (w i) = ∑ a, (1/4 : ℝ) * f a := by
  have h := Iid.average coin n (fun w => f (w i))
  simp only [word_mass] at h
  rw [←h]
  have law : (Line.independent coin).map (fun x => x (i.val : ℤ)) = coin :=
    Measure.infinitePi_map_eval (fun _ : ℤ => coin) _
  have e : (fun x : Path Digit => f (block 0 n x i)) = fun x => f (x (i.val : ℤ)) := by
    simp [MobiusOverlaps.Cuts.block]
  rw [e,←integral_map (measurable_pi_apply _).aemeasurable
      (measurable_of_finite f).aestronglyMeasurable,law,integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul,mass]

theorem entropy_after (σ : Equiv.Perm (Word Digit n)) (f : Fin n → Digit → ℕ)
    (R : Cells (Path Digit))
    (h : ∀ x y, y ∈ R.atPoint x ↔
      ∀ i, f i (σ (block 0 n y) i) = f i (σ (block 0 n x) i)) :
    entropyOf source R = ∑ i, expense (f i) := by
  let g := fun w : Word Digit n => ∑ i, CutOverlaps.bits (charge (f i) (w i))
  have cost : Cells.score source.law univ R (Cells.trivialCells Digit) =
      fun x => g (σ (block 0 n x)) := by
    funext x
    rw [one_score,probabilities σ f R h]
    unfold g CutOverlaps.bits
    rw [Real.log_prod (fun i _ => (charge_pos _ _).ne'),← Finset.sum_neg_distrib,
      Finset.sum_div]
  rw [entropyOf,Cells.entropy,cost,Measure.restrict_univ]
  change (∫ x, (g ∘ σ) (block 0 n x) ∂Line.independent coin) = _
  rw [Iid.average]
  simp only [word_mass,Function.comp_apply]
  rw [← Finset.mul_sum,Equiv.sum_comp,Finset.mul_sum]
  unfold g
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => marginal i (fun a => CutOverlaps.bits (charge (f i) a)))

end Entropy

/-! ## Reading the translated products in base three -/

def encode (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 3 * encode a n + a n

theorem encode_lt {a : ℕ → ℕ} (h : ∀ i, a i < 3) (n : ℕ) : encode a n < 3^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    rw [encode,pow_succ]
    have s := h n
    omega

theorem encode_eq {a b : ℕ → ℕ} (ha : ∀ i, a i < 3) (hb : ∀ i, b i < 3) (n : ℕ) :
    encode a n = encode b n ↔ ∀ i : Fin n, a i.val = b i.val := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    rw [encode,encode]
    constructor
    · intro h
      obtain ⟨last,rest⟩ := pack_digits (ha n) (hb n)
        (show a n + 3 * encode a n = b n + 3 * encode b n by omega)
      intro i
      by_cases hi : i.val = n
      · rw [hi,last]
      exact ih.mp rest ⟨i.val,by omega⟩
    intro h
    rw [ih.mpr (fun i => h i.castSucc)]
    exact congrArg _ (h (Fin.last n))

theorem encode_append (a : ℕ → ℕ) (m n : ℕ) :
    encode a (m+n) = 3^n * encode a m + encode (fun i => a (m+i)) n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    rw [Nat.add_succ,encode,ih,encode,pow_succ]
    ring

theorem encode_add (a b : ℕ → ℕ) (n : ℕ) :
    encode (fun i => a i + b i) n = encode a n + encode b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [encode,ih]
    ring

def third : Digit → RatioMark Bit :=
  RatioMark.maps (fun _ => 1/3) (fun _ => 1)
    (by intros; norm_num) (by intros; norm_num) (by intros; rfl)

def bias (a : Digit) : E := WithLp.toLp 2 (fun j => (a j : ℝ) / 3)

theorem stable (V : AxisLine) : invariant third V := by
  intro a x hx
  have e : (third a).unitaryPart x = x :=
    smul_right_injective E (third a).pos.ne' ((third a).act_unitary x).symm
  exact e.symm ▸ hx

def col (x : Path Digit) (j : Bit) (i : ℕ) := (x i j).val

theorem bit_lt (x : Path Digit) (j : Bit) (i : ℕ) : col x j i < 2 := (x i j).isLt

theorem expand (n : ℕ) (x : Path Digit) (z : E) (j : Bit) :
    (3:ℝ)^n * atWord third bias n x z j = (encode (col x j) n : ℝ) + z j := by
  induction n generalizing z with
  | zero => simp [atWord,multiply,encode]; rfl
  | succ n h =>
    let y : E := bias (x n) + (1/3:ℝ) • z
    change (3:ℝ)^(n+1) * atWord third bias n x y j = _
    rw [pow_succ',mul_assoc,h,encode]
    change 3 * ((encode (col x j) n : ℝ) + ((x n j:ℝ)/3 + 1/3*z j)) = _
    unfold col
    push_cast
    ring

def code (N n : ℕ) (x : Path Digit) :=
  encode (col x 0) n + 3^N * encode (col x 1) n

def baseLine (N : ℕ) := slope (3^N)

theorem base_rank (N : ℕ) : finrank ℝ (baseLine N) = 1 := by
  obtain ⟨a,b,u,e⟩ := slope_rational (3^N)
  rw [baseLine,e,rank u]

theorem price_identity (N n : ℕ) (x y : Path Digit) (z : E) :
    (3:ℝ)^n * form (1,0) (3^N,0) (diff third bias n x y z) =
      (code N n x:ℝ) - (code N n y:ℝ) := by
  have e (j : Bit) : (3:ℝ)^n * diff third bias n x y z j =
      (encode (col x j) n:ℝ) - (encode (col y j) n:ℝ) := by
    change (3:ℝ)^n * (atWord third bias n x z j - atWord third bias n y z j) = _
    rw [mul_sub,expand,expand,add_sub_add_right_eq_sub]
  change (3:ℝ)^n * (coeff (1,0) * diff third bias n x y z 0 +
      coeff (3^N,0) * diff third bias n x y z 1) = _
  rw [mul_add,mul_left_comm _ (coeff _),mul_left_comm _ (coeff _),e,e]
  simp only [coeff,code,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,
    Nat.cast_one]
  ring

theorem code_test (N n : ℕ) (x y : Path Digit) :
    y ∈ (shadow third bias n (baseLine N)).atPoint x ↔ code N n y = code N n x := by
  rw [shadow_eq]
  change (∀ z, diff third bias n y x z ∈ (form (1,0) (3^N,0)).ker) ↔ _
  constructor
  · intro h
    have e := price_identity N n y x 0
    rw [LinearMap.mem_ker.mp (h 0),mul_zero,eq_comm,sub_eq_zero] at e
    exact_mod_cast e
  intro h z
  rw [LinearMap.mem_ker]
  have e := price_identity N n y x z
  rw [h,sub_self] at e
  exact (mul_eq_zero.mp e).resolve_left (by positivity)

def cross (N : ℕ) (x : Path Digit) (i : ℕ) := col x 0 i + col x 1 (N+i)

theorem split_code (m N : ℕ) (x : Path Digit) :
    code N (m+N) x = encode (fun i => col x 0 (m+i)) N +
      3^N * (encode (cross N x) m + 3^m * encode (col x 1) N) := by
  unfold code cross
  rw [encode_append (col x 0) m N,
    show encode (col x 1) (m+N) = _ from
      (congrArg (encode (col x 1)) (Nat.add_comm m N)).trans
      (encode_append (col x 1) N m),encode_add]
  ring

theorem aligned (m N : ℕ) (x y : Path Digit) :
    code N (m+N) x = code N (m+N) y ↔
      (∀ i : Fin m, cross N x i.val = cross N y i.val) ∧
      ∀ i : Fin N, col x 0 (m+i.val) = col y 0 (m+i.val) ∧ col x 1 i.val = col y 1 i.val := by
  have tail (w : Path Digit) (i : ℕ) : col w 0 (m+i) < 3 := (bit_lt w _ _).trans (by decide)
  have head (w : Path Digit) (i : ℕ) : col w 1 i < 3 := (bit_lt w _ _).trans (by decide)
  have pair (w : Path Digit) (i : ℕ) : cross N w i < 3 := by
    have a := bit_lt w 0 i
    have b := bit_lt w 1 (N+i)
    unfold cross
    omega
  rw [split_code,split_code]
  constructor
  · intro h
    obtain ⟨last,rest⟩ := pack_digits
      (encode_lt (a := fun i => col x 0 (m+i)) (tail x) N)
      (encode_lt (a := fun i => col y 0 (m+i)) (tail y) N) h
    obtain ⟨middle,first⟩ := pack_digits (encode_lt (pair x) m) (encode_lt (pair y) m) rest
    exact ⟨(encode_eq (pair x) (pair y) m).mp middle,fun i =>
      ⟨(encode_eq (a := fun i => col x 0 (m+i)) (b := fun i => col y 0 (m+i))
        (tail x) (tail y) N).mp last i,(encode_eq (head x) (head y) N).mp first i⟩⟩
  rintro ⟨a,b⟩
  rw [(encode_eq (pair x) (pair y) m).mpr a,
    (encode_eq (head x) (head y) N).mpr (fun i => (b i).2),
    (encode_eq (a := fun i => col x 0 (m+i)) (b := fun i => col y 0 (m+i))
        (tail x) (tail y) N).mpr (fun i => (b i).1)]

/-! ## Exact block entropy at every length -/

def rotate (m N : ℕ) : Equiv.Perm (Fin (m+N)) :=
  finAddFlip.trans (finCongr (Nat.add_comm N m))

def wire {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Word Digit n) where
  toFun x i := ![x i 0,x (σ i) 1]
  invFun x i := ![x i 0,x (σ.symm i) 1]
  left_inv := by
    intro w
    funext i j
    fin_cases j <;> simp [Bit]
  right_inv := by
    intro w
    funext i j
    fin_cases j <;> simp [Bit]

def tests (m N : ℕ) : Fin (m+N) → Digit → ℕ :=
  Fin.append (fun _ => merge) (fun _ => Corners.digit)

private theorem column_at {n : ℕ} {x : Path Digit} (j : Fin n) (u : Bit) :
    (block 0 n x j u).val = col x u j.val := by
  simp [col,MobiusOverlaps.Cuts.block]

theorem first_digits (m N : ℕ) (x : Path Digit) (i : Fin m) :
    tests m N (i.castAdd N) (wire (rotate m N) (block 0 (m+N) x) (i.castAdd N)) =
      cross N x i.val := by
  rw [tests,Fin.append_left]
  change (block 0 (m+N) x (i.castAdd N) 0).val +
    (block 0 (m+N) x (rotate m N (i.castAdd N)) 1).val = _
  rw [column_at,column_at,rotate,Equiv.trans_apply,finAddFlip_apply_castAdd]
  rfl

theorem last_digits (m N : ℕ) (x : Path Digit) (i : Fin N) :
    tests m N (Fin.natAdd m i) (wire (rotate m N) (block 0 (m+N) x) (Fin.natAdd m i)) =
      col x 0 (m+i.val) + 2 * col x 1 i.val := by
  rw [tests,Fin.append_right]
  change (block 0 (m+N) x (Fin.natAdd m i) 0).val +
    2 * (block 0 (m+N) x (rotate m N (Fin.natAdd m i)) 1).val = _
  rw [column_at,column_at,rotate,Equiv.trans_apply,finAddFlip_apply_natAdd]
  rfl

theorem prices (m N : ℕ) :
    bill source third bias (m+N) (baseLine N) = 3/2 * m + 2 * N := by
  have h (x y : Path Digit) :
      y ∈ (shadow third bias (m+N) (baseLine N)).atPoint x ↔ ∀ i,
        tests m N i (wire (rotate m N) (block 0 (m+N) y) i) =
        tests m N i (wire (rotate m N) (block 0 (m+N) x) i) := by
    rw [code_test,aligned]
    constructor
    · rintro ⟨a,b⟩ i
      refine Fin.addCases ?_ ?_ i
      · intro j
        rw [first_digits,first_digits,a j]
      intro j
      rw [last_digits,last_digits,(b j).1,(b j).2]
    intro eq
    constructor
    · intro i
      have e := eq (i.castAdd N)
      rwa [first_digits,first_digits] at e
    intro i
    have e := eq (Fin.natAdd m i)
    rw [last_digits,last_digits] at e
    exact pack_digits (bit_lt y 0 _) (bit_lt x 0 _) e
  rw [bill,entropy_after (wire (rotate m N)) (tests m N) _ h, Fin.sum_univ_add]
  simp only [tests,Fin.append_left,Fin.append_right,merge_cost,retain_cost,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem bound_all (n N : ℕ) :
    bill source third bias n (baseLine N) ≤ 2 * n := by
  rw [← Dyadic.base_entropy n]
  apply entropy_refinement source
  intro x y h
  rw [shadow_eq]
  rw [Dyadic.full_cell] at h
  intro z
  rw [multiply_depends _ n h,sub_self]
  exact Submodule.zero_mem _

theorem early {n N : ℕ} (h : n ≤ N) :
    bill source third bias n (baseLine N) = 2 * n := by
  have add : bill source third bias N (baseLine N) ≤
      bill source third bias n (baseLine N) + bill source third bias (N-n) (baseLine N) := by
    simp only [bill_invariant source third bias (stable _)]
    have e := CutOverlaps.subadditive (induced third bias (baseLine N)) source n (N-n)
    rwa [Nat.add_sub_of_le h] at e
  have start := prices 0 N
  rw [Nat.zero_add,Nat.cast_zero,mul_zero,zero_add] at start
  have tail := bound_all (N-n) N
  rw [Nat.cast_sub h] at tail
  exact le_antisymm (bound_all n N) (by linarith only [add,start,tail])

theorem all_prices (n N : ℕ) :
    bill source third bias n (baseLine N) = 3/2 * (n:ℝ) + (min n N:ℕ) / 2 := by
  rcases le_total n N with h|h
  · rw [min_eq_left h,early h]
    ring
  have p := prices (n-N) N
  rw [Nat.sub_add_cancel h,Nat.cast_sub h] at p
  rw [p,min_eq_right h]
  ring

/-! ## The limiting optimum for the fixed four-corner system -/

def exponent : ℝ := Real.log 3 / Real.log 2

theorem contraction : Natural.chi source third = exponent := by
  change (∫ _ : Path Digit, CutOverlaps.bits (1/3) ∂source.law) = _
  rw [integral_const,probReal_univ,one_smul,CutOverlaps.bits,one_div,Real.log_inv,neg_neg]
  rfl

theorem strict_bounds : 3/2 < exponent ∧ exponent < 2 := by
  have h := Real.log_lt_log (by positivity : (0:ℝ) < 2^3) (show (2:ℝ)^3 < 3^2 by norm_num)
  have u := Real.log_lt_log (by norm_num : (0:ℝ) < 3) (show (3:ℝ) < 2^2 by norm_num)
  rw [Real.log_pow,Real.log_pow] at h
  rw [Real.log_pow] at u
  norm_num at h u
  rw [exponent,lt_div_iff₀ log_two_pos,div_lt_iff₀ log_two_pos]
  constructor <;> linarith only [h,u]

theorem exponent_pos : 0 < exponent := by linarith only [strict_bounds.1]

theorem proper (N : ℕ) : baseLine N ≠ ⊤ := by
  intro h
  have e := base_rank N
  rw [h,finrank_top] at e
  simp [Space,Bit] at e

theorem above_line {X V : AxisLine} (rank : finrank ℝ X = 1) (le : X ≤ V) :
    V = X ∨ V = ⊤ := by
  by_cases e : V = ⊤
  · exact Or.inr e
  have lt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr e)
  rw [finrank_top,show finrank ℝ E = 2 by simp [E,Space,Bit]] at lt
  exact Or.inl (Submodule.eq_of_le_of_finrank_le le (by rw [rank];omega)).symm

theorem two_planes {N : ℕ} {V : AxisLine} (le : baseLine N ≤ V) :
    V = baseLine N ∨ V = ⊤ := above_line (base_rank N) le

theorem upper_cost (N n : ℕ) : trial source third bias (baseLine N) n ⊤ = 1 := by
  have full (x : Path Digit) : (shadow third bias n ⊤).atPoint x = univ := by
    ext y
    simp only [shadow_eq,Submodule.mem_top,implies_true,mem_univ]
  have zero : Cells.score source.law univ (shadow third bias n ⊤) (Cells.trivialCells Digit) =
      fun _ => 0 := by
    funext x
    rw [one_score,full,probReal_univ,CutOverlaps.bits,Real.log_one,neg_zero,zero_div]
  rw [trial,bill,entropyOf,Cells.entropy,zero,integral_zero,zero_div,zero_div,add_zero,
    base_rank,finrank_top]
  norm_num [Space,Bit]

theorem lower_cost (N n : ℕ) :
    trial source third bias (baseLine N) n (baseLine N) =
    (3/2 * (n:ℝ) + (min n N:ℕ)/2) / n / exponent := by
  rw [trial,sub_self,zero_add,all_prices,contraction]

theorem limit_lower (N : ℕ) :
    objective third bias source (baseLine N) (baseLine N) = 3/2 / exponent := by
  have z : Tendsto (fun n : ℕ => (N:ℝ)/2 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have e := ((tendsto_const_nhds (x := (3/2:ℝ))).add z).div_const exponent
  rw [add_zero] at e
  apply tendsto_nhds_unique (trial_limit source third bias (baseLine N) (stable _))
  refine e.congr' ?_
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with n hn pos
  rw [lower_cost,min_eq_right hn,add_div ((3:ℝ)/2*n) _ _,
    mul_div_cancel_right₀ _ (by positivity)]

theorem limit_upper (N : ℕ) : objective third bias source (baseLine N) ⊤ = 1 := by
  apply tendsto_nhds_unique (trial_limit source third bias (baseLine N) inv_top)
  exact tendsto_const_nhds.congr (fun n => (upper_cost N n).symm)

theorem strict_gap : 3/2 / exponent < 1 :=
  (div_lt_iff₀ exponent_pos).mpr (by rw [one_mul]; exact strict_bounds.1)

theorem real_best (N : ℕ) :
    IsLeast (scores third bias source (baseLine N)) (3/2 / exponent) := by
  refine ⟨⟨baseLine N,le_rfl,stable _,limit_lower N⟩,?_⟩
  rintro _ ⟨V,h,_,rfl⟩
  rcases two_planes h with rfl|rfl
  · exact (limit_lower N).ge
  exact strict_gap.le.trans_eq (limit_upper N).symm

theorem real_second (N : ℕ) : barrier third bias source (baseLine N) = 1 := by
  apply le_antisymm _ (one_le_barrier (p := source) (s := third)
    (contraction.symm ▸ exponent_pos) bias (stable _) (proper N))
  have h := barrier_member (real_best N)
    ⟨baseLine N,⟨le_rfl,stable _⟩,⊤,⟨le_top,inv_top⟩,proper N,rfl⟩
  rwa [limit_lower,limit_upper,max_eq_right strict_gap.le] at h

theorem real_only (N : ℕ) (V : AxisLine) :
    best source third bias (baseLine N) (3/2 / exponent) V ↔ V = baseLine N := by
  constructor
  · rintro ⟨le,_,h⟩
    rcases two_planes le with e|e
    · exact e
    rw [e,limit_upper] at h
    exact (strict_gap.ne' h).elim
  rintro rfl
  exact ⟨le_rfl,stable _,limit_lower N⟩

theorem legal : Report third bias source :=
  (general (ρ := fun _ : Digit => (1:ℝ)/3)
    (U := fun _ => (1 : Module.End ℝ E)) (by intros;norm_num)
    (by intros;norm_num) (by intros;rfl) source Dyadic.positive bias).1

theorem spans : affineSpan ℝ (range (coding third bias)) = ⊤ := by
  have mem (a : Digit) : (1/2:ℝ) • corner a ∈ range (coding third bias) := by
    let x : Path Digit := fun _ => a
    let f := Affine.letter (RatioMark.linear third) bias
    let z : E := (1/2:ℝ) • corner a
    have h : f a z = z := by
      ext j
      change (a j:ℝ)/3 + 1/3*((1/2)*(a j:ℝ)) = 1/2*(a j:ℝ)
      ring
    have e (n : ℕ) : multiply f n x z = z := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change multiply f n x (f a z) = _
        rw [h,ih]
    exact ⟨x,tendsto_nhds_unique (legal.tends x z) (tendsto_const_nhds.congr fun n => (e n).symm)⟩
  let S := affineSpan ℝ (range (coding third bias))
  have half (a : Digit) : (1/2:ℝ) • corner a ∈ S := subset_affineSpan ℝ _ (mem a)
  have zero : (0:E) ∈ S := by
    have e : corner (fun _ => 0) = 0 := by
      ext i
      change (((0:Bit):ℕ):ℝ) = 0
      norm_num
    simpa only [e,smul_zero] using half (fun _ => 0)
  have inside (a : Digit) : corner a ∈ S := by
    have p := AffineSubspace.vsub_mem_direction (half a) zero
    rw [vsub_eq_sub,sub_zero] at p
    have u := S.direction.smul_mem (2:ℝ) p
    rw [smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul] at u
    simpa only [vadd_eq_add,add_zero] using AffineSubspace.vadd_mem_of_mem_direction u zero
  have target : affineSpan ℝ ((S : Set E)) = ⊤ := Corners.corner_span inside
  exact top_unique (target.ge.trans (affineSpan_le.mpr (Subset.rfl)))

theorem projected_dimension (N : ℕ) :
    Ball.Hausdorff ((law third bias source).map (perpendicular (baseLine N))) (3/2 / exponent) := by
  have h := spanning_formula (ρ := fun _ : Digit => (1:ℝ)/3)
    (U := fun _ => (1 : Module.End ℝ E)) (by intros;norm_num)
    (by intros;norm_num) (by intros;rfl) source Dyadic.positive bias spans
  have e : projected third bias source (baseLine N) = 3/2 / exponent :=
    (h.2.2 (baseLine N) (stable _)).unique (real_best N)
  rw [←e]
  exact h.1.quotient _ (stable _)

/-! ## A single switch, with no tie -/

theorem no_integer_multiple {n m : ℕ} (hn : n ≠ 0) : (n:ℝ) * exponent ≠ m := by
  intro e
  rw [exponent,←mul_div_assoc,div_eq_iff log_two_pos.ne'] at e
  have pow : (3:ℝ)^n = 2^m := by
    apply Real.log_injOn_pos (show 0 < (3:ℝ)^n by positivity)
      (show 0 < (2:ℝ)^m by positivity)
    rw [Real.log_pow,Real.log_pow,e]
  have eq : (3:ℕ)^n = 2^m := by exact_mod_cast pow
  have divide : 3 ∣ (2:ℕ)^m := eq ▸ (dvd_pow_self 3 hn)
  exact (by decide : ¬ 3 ∣ (2:ℕ)) ((by decide : Nat.Prime 3).dvd_of_dvd_pow divide)

def threshold := 2 * exponent - 3

theorem window : (1:ℝ) / 6 < threshold ∧ threshold < 1/5 := by
  have lo := Real.log_lt_log (by norm_num : (0:ℝ) < 2^19) (show (2:ℝ)^19 < 3^12 by norm_num)
  have hi := Real.log_lt_log (by norm_num : (0:ℝ) < 3^5) (show (3:ℝ)^5 < 2^8 by norm_num)
  rw [Real.log_pow,Real.log_pow] at lo hi
  norm_num at lo hi
  have a : 19/12 < exponent := (lt_div_iff₀ log_two_pos).mpr (by linarith only [lo])
  have b : exponent < 8/5 := (div_lt_iff₀ log_two_pos).mpr (by linarith only [hi])
  unfold threshold
  constructor <;> linarith only [a,b]

theorem never_equal {n : ℕ} (hn : n ≠ 0) (N : ℕ) : threshold * n ≠ (N:ℝ) := by
  intro e
  apply no_integer_multiple (n := 2*n) (m := 3*n+N) (by omega)
  push_cast
  unfold threshold at e
  linarith only [e]

theorem sign {n : ℕ} (hn : n ≠ 0) (N : ℕ) :
    ((threshold * n < (N:ℝ)) ∧ 1 < trial source third bias (baseLine N) n (baseLine N)) ∨
    (((N:ℝ) < threshold * n) ∧ trial source third bias (baseLine N) n (baseLine N) < 1) := by
  have r : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have small : threshold * n < n := mul_lt_of_lt_one_left r
    (window.2.trans (by norm_num))
  rw [lower_cost,Nat.cast_min]
  rcases lt_or_gt_of_ne (never_equal hn N) with h|h
  · refine Or.inl ⟨h,?_⟩
    have e := lt_min small h
    rw [lt_div_iff₀ exponent_pos,lt_div_iff₀ r]
    unfold threshold at e
    linarith only [e]
  refine Or.inr ⟨h,?_⟩
  rw [min_eq_right (h.trans small).le,div_lt_iff₀ exponent_pos,div_lt_iff₀ r]
  unfold threshold at h
  linarith only [h]

theorem wins {n N : ℕ} {Y : AxisLine} (covers : baseLine N ≤ Y)
    (strict : ∀ V : AxisLine, baseLine N ≤ V → V ≠ Y →
      trial source third bias (baseLine N) n Y < trial source third bias (baseLine N) n V) :
    ∀ V, baseLine N ≤ V →
      (average third (trial source third bias (baseLine N) n) V =
        optimum source third bias (baseLine N) n ↔ V = Y) := by
  obtain ⟨X,x,_,e,h,_⟩ := selector source third bias legal.positive (stable (baseLine N)) n
  have low := h.2 (show trial source third bias (baseLine N) n Y ∈
    values source third bias (baseLine N) n from ⟨Y,covers,average_fixed _ (stable _)⟩)
  have eq : X = Y := by
    by_contra ne
    exact (strict X x ne).not_ge (e.trans_le low)
  rw [eq] at e
  intro V v
  rw [average_fixed _ (stable _),←e]
  exact ⟨fun cost => by_contra fun ne => (strict V v ne).ne' cost,fun h => h.symm ▸ rfl⟩

theorem switch (N n : ℕ) (hn : n ≠ 0) :
    ∀ V, baseLine N ≤ V →
      (average third (trial source third bias (baseLine N) n) V =
        optimum source third bias (baseLine N) n ↔
          V = if threshold * n < (N:ℝ) then ⊤ else baseLine N) := by
  rcases sign hn N with ⟨b,h⟩ | ⟨b,h⟩
  · simp only [if_pos b]
    apply wins le_top
    intro V v ne
    rw [(two_planes v).resolve_right ne,upper_cost]
    exact h
  simp only [if_neg b.not_gt]
  apply wins le_rfl
  intro V v ne
  rw [(two_planes v).resolve_left ne,upper_cost]
  exact h

theorem crossover {N n : ℕ} (hn : n ≠ 0) :
    (n ≤ 5*N → average third (trial source third bias (baseLine N) n) ⊤ =
      optimum source third bias (baseLine N) n) ∧
    (6*N ≤ n → average third (trial source third bias (baseLine N) n) (baseLine N) =
      optimum source third bias (baseLine N) n) := by
  have r : (0:ℝ) < n := by positivity
  constructor
  · intro e
    have cast : (n:ℝ) ≤ 5*N := by exact_mod_cast e
    have early : threshold * n < (N:ℝ) := by
      linarith only [cast,mul_lt_mul_of_pos_right window.2 r]
    apply (switch N n hn ⊤ le_top).mpr
    rw [if_pos early]
  intro e
  have cast : 6 * (N:ℝ) ≤ n := by exact_mod_cast e
  have late : (N:ℝ) < threshold * n := by
    linarith only [cast,mul_lt_mul_of_pos_right window.1 r]
  apply (switch N n hn _ le_rfl).mpr
  rw [if_neg late.not_gt]

theorem initial_margin {N n : ℕ} (hn : n ≠ 0) (le : n ≤ N) :
    optimum source third bias (baseLine N) n = 1 ∧
    second third bias source (baseLine N) n = 2 / exponent := by
  have e := (crossover (N := N) hn).1 (by omega)
  rw [average_fixed _ inv_top,upper_cost] at e
  have bottom : trial source third bias (baseLine N) n (baseLine N) = 2 / exponent := by
    rw [trial,sub_self,zero_add,early le,mul_div_cancel_right₀ _ (by positivity),contraction]
  have high : 1 ≤ 2 / exponent := (le_div_iff₀ exponent_pos).mpr
    (by rw [one_mul];exact strict_bounds.2.le)
  refine ⟨e.symm,(second_scan third bias source legal.positive (stable _) (proper N) n).2.unique ?_⟩
  refine ⟨⟨baseLine N,⟨le_rfl,stable _⟩,⊤,⟨le_top,inv_top⟩,proper N,?_⟩,?_⟩
  · rw [bottom,upper_cost,max_eq_left high]
  rintro _ ⟨V,v,W,w,ne,rfl⟩
  rcases two_planes v.1 with u|u
  · exact le_max_of_le_left (by rw [u,bottom])
  have r := (two_planes w.1).resolve_right (fun eq => ne (u.trans eq.symm))
  exact le_max_of_le_right (by rw [r,bottom])

/-! ## A fixed comparison line with different limiting dimension -/

/-- A second test direction deliberately defined using a slope whose
irrationality already occurs in the proof of the strict switch. -/
def probe : E →ₗ[ℝ] ℝ where
  toFun x := x 0 + exponent * x 1
  map_add' x y := by simp [mul_add]; ring
  map_smul' t x := by simp; ring

def reference : AxisLine := probe.ker

theorem reference_rank : finrank ℝ reference = 1 := by
  have nz : probe ≠ 0 := by
    intro e
    have h : probe (corner ![1,0]) = 0 := by rw [e]; rfl
    change ((1:Bit):ℝ) + exponent * ((0:Bit):ℝ) = 0 at h
    norm_num [Bit] at h
  have a := Module.Dual.finrank_ker_add_one_of_ne_zero nz
  have b : finrank ℝ E = 2 := by simp [E,Space,Bit]
  change finrank ℝ probe.ker + 1 = finrank ℝ E at a
  exact Nat.add_right_cancel (show finrank ℝ probe.ker + 1 = 1+1 from a.trans b)

private theorem column_le {a b c d : ℕ}
    (e : (a:ℝ) + exponent * b = (c:ℝ) + exponent * d) : d ≤ b := by
  by_contra! lt
  have h : c ≤ a := by
    have x : (b:ℝ) < d := by exact_mod_cast lt
    have i := mul_lt_mul_of_pos_left x exponent_pos
    exact_mod_cast (show (c:ℝ) ≤ a by linarith only [e,i])
  apply no_integer_multiple (n := d-b) (m := a-c) (by omega)
  rw [Nat.cast_sub lt.le,Nat.cast_sub h]
  linarith only [e]

private theorem same_columns {a b c d : ℕ}
    (e : (a:ℝ) + exponent * b = (c:ℝ) + exponent * d) : a = c ∧ b = d := by
  have x := le_antisymm (column_le e.symm) (column_le e)
  rw [x,add_left_inj] at e
  exact ⟨by exact_mod_cast e,x⟩

theorem matching {x y : Path Digit} {n : ℕ}
    (h : encode (col x 0) n = encode (col y 0) n ∧
      encode (col x 1) n = encode (col y 1) n) : block 0 n x = block 0 n y := by
  have ht (a : Path Digit) (j : Bit) (i : ℕ) : col a j i < 3 :=
    (bit_lt a j i).trans (by decide)
  funext i j
  apply Fin.ext
  fin_cases j
  · simpa [col,MobiusOverlaps.Cuts.block,Bit] using
      (encode_eq (ht x 0) (ht y 0) n).mp h.1 i
  simpa [col,MobiusOverlaps.Cuts.block,Bit] using
    (encode_eq (ht x 1) (ht y 1) n).mp h.2 i

theorem reference_table (n : ℕ) :
    shadow third bias n reference = productLabel (induced Dyadic.marks Dyadic.offsets ⊥) n := by
  apply Cells.ext
  intro x
  ext y
  rw [shadow_eq,full_cell]
  change (∀ z, diff third bias n y x z ∈ probe.ker) ↔ block 0 n y = block 0 n x
  constructor
  · intro h
    have eq := LinearMap.mem_ker.mp (h 0)
    change atWord third bias n y 0 0 - atWord third bias n x 0 0 +
      exponent * (atWord third bias n y 0 1 - atWord third bias n x 0 1) = 0 at eq
    apply matching
    apply same_columns
    have scaled := congrArg ((3:ℝ)^n * ·) eq
    dsimp only at scaled
    rw [mul_add,mul_left_comm _ exponent,mul_sub,mul_sub,expand,expand,expand,expand] at scaled
    linarith only [scaled]
  intro h z
  rw [diff,atWord,atWord,multiply_depends _ n h,sub_self]
  exact Submodule.zero_mem _

theorem same_table {n N : ℕ} (h : n ≤ N) :
    shadow third bias n (baseLine N) = shadow third bias n reference := by
  rw [reference_table]
  apply Cells.ext
  intro x
  ext y
  rw [code_test,full_cell]
  constructor
  · intro e
    have hd (w : Path Digit) : encode (col w 0) n < 3^N :=
      (encode_lt (a := col w 0) (fun i => (bit_lt w 0 i).trans (by decide)) n).trans_le
        (Nat.pow_le_pow_right (by decide) h)
    exact matching (pack_digits (hd y) (hd x) e)
  intro eq
  exact (code_test N n x y).mp ((shadow_eq third bias n x y).mpr (fun z => by
    rw [multiply_depends _ n eq,sub_self]
    exact Submodule.zero_mem _))

theorem reference_cost : objective third bias source reference reference = 2 / exponent := by
  apply tendsto_nhds_unique (trial_limit source third bias reference (stable _))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [trial,sub_self,zero_add,bill,reference_table,Dyadic.base_entropy,contraction,
    mul_div_cancel_right₀ _ (by positivity)]

theorem high_reference : 1 < 2 / exponent := by
  rw [lt_div_iff₀ exponent_pos,one_mul]
  exact strict_bounds.2

theorem reference_top : objective third bias source reference ⊤ = 1 := by
  rw [objective,top_rate,zero_div,add_zero,reference_rank,finrank_top]
  norm_num [Space,Bit]

theorem reference_least : IsLeast (scores third bias source reference) 1 := by
  refine ⟨⟨⊤,le_top,inv_top,reference_top⟩,?_⟩
  rintro _ ⟨V,h,_,rfl⟩
  rcases above_line reference_rank h with rfl|rfl
  · exact high_reference.le.trans_eq reference_cost.symm
  exact reference_top.ge

theorem reference_only (V : AxisLine) :
    best source third bias reference 1 V ↔ V = ⊤ := by
  constructor
  · rintro ⟨le,_,h⟩
    rcases above_line reference_rank le with e|e
    · rw [e,reference_cost] at h
      exact (high_reference.ne' h).elim
    exact e
  rintro rfl
  exact ⟨le_top,inv_top,reference_top⟩

theorem reference_dimension :
    Ball.Hausdorff ((law third bias source).map (perpendicular reference)) 1 := by
  have h := spanning_formula (ρ := fun _ : Digit => (1:ℝ)/3)
    (U := fun _ => (1 : Module.End ℝ E)) (by intros;norm_num)
    (by intros;norm_num) (by intros;rfl) source Dyadic.positive bias spans
  have e := (h.2.2 reference (stable _)).unique reference_least
  rw [←e]
  exact h.1.quotient _ (stable _)

/-- The fixed system has one reference line with projected dimension one.
For every finite observation horizon it has another line with exactly the
same partitions up to that horizon, strictly smaller projected dimension,
and a different choice between the base and the full plane. Both optimum
kernels are unique. -/
theorem indistinguishable (N : ℕ) :
    finrank ℝ reference = 1 ∧ finrank ℝ (baseLine N) = 1 ∧
    (∀ n ≤ N, shadow third bias n (baseLine N) = shadow third bias n reference) ∧
    projected third bias source reference = 1 ∧
    projected third bias source (baseLine N) = 3/2 / exponent ∧ 3/2 / exponent < 1 ∧
    (∀ V, best source third bias reference 1 V ↔ V = ⊤) ∧
    (∀ V, best source third bias (baseLine N) (3/2 / exponent) V ↔ V = baseLine N) := by
  have h := spanning_formula (ρ := fun _ : Digit => (1:ℝ)/3)
    (U := fun _ => (1 : Module.End ℝ E)) (by intros;norm_num)
    (by intros;norm_num) (by intros;rfl) source Dyadic.positive bias spans
  exact ⟨reference_rank,base_rank N,fun _ hn => same_table hn,
    (h.2.2 reference (stable _)).unique reference_least,
    (h.2.2 (baseLine N) (stable _)).unique (real_best N),
    strict_gap,reference_only,real_only N⟩

/-- No finite prefix of the exact collision partitions at the reference
line determines its projected dimension, even among lines with a unique
optimal kernel. The statement does not restrict tests of the slope itself. -/
theorem no_finite_prefix :
    ¬ ∃ N : ℕ, ∀ V : AxisLine, finrank ℝ V = 1 →
      (∀ n ≤ N, shadow third bias n V = shadow third bias n reference) →
      (∃! W, best source third bias V (projected third bias source V) W) →
      projected third bias source V = projected third bias source reference := by
  rintro ⟨N,decides⟩
  obtain ⟨_,r,t,u,v,lt,_,only⟩ := indistinguishable N
  have unique : ∃! W, best source third bias (baseLine N)
      (projected third bias source (baseLine N)) W := by
    rw [v]
    exact ⟨baseLine N,(only _).mpr rfl,fun W w => (only W).mp w⟩
  exact lt.ne (v.symm.trans ((decides _ r t unique).trans u))

/-- A single fixed system and source, with an arbitrarily late change
of the unique winning plane and a fixed, positive limiting gap. -/
theorem late_switch (N : ℕ) :
    let T := baseLine N
    T ≠ ⊤ ∧ Ball.Hausdorff ((law third bias source).map (perpendicular T)) (3/2 / exponent) ∧
    (∀ n : ℕ, bill source third bias n T = 3/2 * (n:ℝ) + (min n N:ℕ) / 2) ∧
    (∀ W, best source third bias T (3/2 / exponent) W ↔ W = T) ∧
    barrier third bias source T = 1 ∧ 0 < 1 - 3/2 / exponent ∧
    Tendsto (fun n => second third bias source T n - optimum source third bias T n)
      atTop (𝓝 (1 - 3/2 / exponent)) ∧
    (∀ n : ℕ, n ≠ 0 → n ≤ N →
      optimum source third bias T n = 1 ∧ second third bias source T n = 2 / exponent) ∧
    (∀ n : ℕ, n ≠ 0 → ∀ V, T ≤ V →
       (average third (trial source third bias T n) V = optimum source third bias T n ↔
          V = if threshold * n < (N:ℝ) then ⊤ else T)) := by
  have conv := difference_limit legal.positive (stable _) (proper N) (real_best N)
  rw [real_second] at conv
  exact ⟨proper N,projected_dimension N,fun n => all_prices n N,real_only N,real_second N,
    sub_pos.mpr strict_gap,conv,fun _ hn le => initial_margin hn le,switch N⟩

end Delayed

end Competition
end Orient
end CutOverlaps.Dictionary.MetricCode
end
