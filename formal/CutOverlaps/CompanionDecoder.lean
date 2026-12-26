import CutOverlaps.CoastReports
import CutOverlaps.CompanionMaps

/-! A single Borel decoder reads every expanded symbol and hence the initial bit fragment. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Renewal

local notation "Sym" => Bool ⊕ Bool
local notation "Tape" => Path (Bool ⊕ Bool)
local notation "Base" => Bool ⊕ Unit

open Line Components

def first (z : ℝ) : Base :=
  if z ≤ 1/8 then .inl false else if z ≤ 1/2 then .inl true else .inr ()

def peel (z : ℝ) : ℝ :=
  if z ≤ 1/8 then 8*z else if z ≤ 1/2 then 4*z-1 else Real.sqrt (32*z-20) - 2

theorem decode_basic (a : Base) {z : ℝ} (hz : z ∈ Line.segment) :
    first (basic a z) = a ∧ peel (basic a z) = z := by
  rcases a with ⟨_ | _⟩ | ⟨⟨⟩⟩
  · have h : z/8 ≤ 1/8 := by linarith only [hz.2]
    simp only [basic,maps,first,peel,h,if_true,true_and]
    ring
  · have h : ¬ (1+z)/4 ≤ 1/8 := by linarith only [hz.1]
    have k : (1+z)/4 ≤ 1/2 := by linarith only [hz.2]
    simp only [basic,maps,first,peel,h,k,if_true,if_false,true_and]
    ring
  · have h : ¬ H z ≤ 1/8 := by linarith only [(H_bounds hz).1]
    have k : ¬ H z ≤ 1/2 := by linarith only [(H_bounds hz).1]
    have t : 32*H z-20 = (z+2)^2 := by unfold H; ring
    simp only [basic,first,peel,h,k,if_false,true_and,t,
      Real.sqrt_sq (show 0 ≤ z+2 by linarith only [hz.1])]
    ring

theorem peel_measurable : Measurable peel := by
  unfold peel
  apply Measurable.ite measurableSet_Iic
  · fun_prop
  apply Measurable.ite measurableSet_Iic <;> fun_prop

def readBit (j : ℕ) (z : ℝ) : Option Bool :=
  Sum.elim some (fun _ => none) (first (peel^[j] z))

theorem readBit_measurable [MeasurableSpace (Option Bool)] (j : ℕ) :
    Measurable (readBit j) := by
  have h : Measurable (fun z : ℝ => Sum.elim some (fun _ => none) (first z)) := by
    have e : (fun z : ℝ => Sum.elim some (fun _ => none) (first z)) =
        fun z : ℝ => if z ≤ 1/8 then some false else if z ≤ 1/2 then some true else none := by
      funext z
      unfold first
      split_ifs <;> rfl
    rw [e]
    exact Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iic measurable_const measurable_const)
  exact h.comp (peel_measurable.iterate j)

def decoded (z : ℝ) : Tape := fun i =>
  Sum.elim Sum.inl (fun _ => .inr false) (first (peel^[i.toNat] z))

theorem decoded_measurable : Measurable decoded := by
  have h : Measurable (fun z : ℝ =>
      Sum.elim Sum.inl (fun _ => (Sum.inr false : Bool ⊕ Bool)) (first z)) := by
    have e : (fun z : ℝ => Sum.elim Sum.inl (fun _ => (Sum.inr false : Bool ⊕ Bool)) (first z)) =
        fun z : ℝ => if z ≤ 1/8 then .inl false else if z ≤ 1/2 then .inl true else .inr false := by
      funext z
      unfold first
      split_ifs <;> rfl
    rw [e]
    exact Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iic measurable_const measurable_const)
  exact measurable_pi_lambda _ fun i => h.comp (peel_measurable.iterate i.toNat)

theorem peel_before (x : Tape) (j : ℕ) (h : ∀ i : ℕ, i < j → ∃ v, x i = .inl v) :
    peel^[j] (point maps x) = point maps (shift j x) := by
  induction j with
  | zero =>
    have e : shift (0:ℤ) x = x := by funext i; simp [shift]
    rw [Nat.cast_zero,e]
    rfl
  | succ j ih =>
    have e : shift (↑(j+1:ℕ)) x = shift 1 (shift j x) := by
      funext i
      simp only [shift]
      congr 1
      omega
    obtain ⟨v,hv⟩ := h j (Nat.lt_succ_self j)
    have here : shift j x 0 = .inl v := by simp [shift,hv]
    rw [Function.iterate_succ_apply',ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),
      point_step (shift j x),here,e]
    exact (decode_basic (.inl v) (point_mem _)).2

theorem first_before (x : Tape) (j : ℕ) (h : ∀ i : ℕ, i < j → ∃ v, x i = .inl v) :
    first (peel^[j] (point maps x)) = Sum.elim Sum.inl (fun _ => .inr ()) (x j) := by
  rw [peel_before x j h,point_step (shift j x)]
  have here : shift j x 0 = x j := by simp [shift]
  rw [here]
  rcases x j with v | ⟨_ | _⟩
  · exact (decode_basic (.inl v) (point_mem _)).1
  · exact (decode_basic (.inr ()) (point_mem _)).1
  · exact (decode_basic (.inr ()) (H_forward (point_mem _))).1

theorem readBit_eq (x : Tape) (j : ℕ) (h : ∀ i : ℕ, i < j → ∃ v, x i = .inl v) :
    readBit j (point maps x) = Sum.elim some (fun _ => none) (x j) := by
  rw [readBit,first_before x j h]
  cases x j <;> rfl

theorem decoded_before (x : Tape) (j : ℕ) (h : ∀ i : ℕ, i < j → ∃ v, x i = .inl v) :
    decoded (point maps x) j = Sum.elim Sum.inl (fun _ => .inr false) (x j) := by
  rw [decoded,Int.toNat_natCast,first_before x j h]
  cases x j <;> rfl

def readFrag (z : ℝ) : List Bool := frag (decoded z)

theorem readFrag_measurable [MeasurableSpace (List Bool)] : Measurable readFrag :=
  frag_measurable.comp decoded_measurable

theorem readFrag_eq (x : Tape) : readFrag (point maps x) = frag x := by
  unfold readFrag
  by_cases has : ∃ j : ℕ, ∃ a, x j = .inr a
  · let n := Nat.find has
    have mark : ∃ a, x n = .inr a := Nat.find_spec has
    have pre (i : ℕ) (hi : i < n) : ∃ v, x i = .inl v := by
      rcases he : x i with v | a
      · exact ⟨v,rfl⟩
      · exact False.elim (Nat.find_min has hi ⟨a,he⟩)
    have same (i : ℕ) (hi : i < n) : decoded (point maps x) i = x i := by
      obtain ⟨v,hv⟩ := pre i hi
      rw [decoded_before x i (fun j hj => pre j (lt_trans hj hi)),hv]
      rfl
    have good : stop n (decoded (point maps x)) := by
      refine ⟨fun i hi => by rw [same i hi]; exact pre i hi,?_⟩
      obtain ⟨a,ha⟩ := mark
      exact ⟨false,by rw [decoded_before x n pre,ha]; rfl⟩
    rw [frag_eq good,frag_eq (x:=x) (n:=n) ⟨pre,mark⟩,fragAt,fragAt]
    exact congrArg List.ofFn (funext fun i => congrArg bit (same i.val i.isLt))
  have all (i : ℕ) : ∃ v, x i = .inl v := by
    rcases he : x i with v | a
    · exact ⟨v,rfl⟩
    · exact False.elim (has ⟨i,a,he⟩)
  rw [frag_empty has]
  apply frag_empty
  rintro ⟨j,a,ha⟩
  obtain ⟨v,hv⟩ := all j
  rw [decoded_before x j (fun i _ => all i),hv] at ha
  contradiction

end CutOverlaps.Renewal
end

/-! Finite products recover the entire expanded word. Evaluation at one already suffices, since no nonempty basic image contains that endpoint. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Renewal

local notation "Sym" => Bool ⊕ Bool
local notation "Tape" => Path (Bool ⊕ Bool)
local notation "Base" => Bool ⊕ Unit

open Line Components

open TestGeometry

def replace : Sym → List Base
  | .inl v => [.inl v]
  | .inr false => [.inr ()]
  | .inr true => [.inr (),.inr ()]

def expanded : ℕ → Tape → List Base
  | 0, _ => []
  | n+1, x => expanded n x ++ replace (x n)

def spell (w : List Base) (z : ℝ) := w.foldr basic z

theorem spell_cons (a : Base) (w : List Base) (z : ℝ) :
    spell (a :: w) z = basic a (spell w z) := rfl

theorem spell_append (u v : List Base) (z : ℝ) :
    spell (u ++ v) z = spell u (spell v z) := by
  simp [spell]

theorem spell_map (a : Sym) (z : ℝ) : spell (replace a) z = maps a z := by
  rcases a with v | ⟨_ | _⟩ <;> rfl

theorem expanded_length (n : ℕ) (x : Tape) :
    n ≤ (expanded n x).length ∧ (expanded n x).length ≤ 2*n := by
  induction n with
  | zero => simp [expanded]
  | succ n ih =>
    have h : 1 ≤ (replace (x n)).length ∧ (replace (x n)).length ≤ 2 := by
      rcases x n with v | ⟨_ | _⟩ <;> simp [replace]
    rw [expanded,List.length_append]
    omega

theorem product_spell (n : ℕ) (x : Tape) (z : ℝ) :
    composeMaps maps n x z = spell (expanded n x) z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [expanded,spell_append,spell_map,←ih]
    rfl

theorem basic_bounds (a : Base) {x : ℝ} (hx : x ∈ Line.segment) :
    0 ≤ basic a x ∧ basic a x ≤ 29/32 := by
  rcases a with ⟨_ | _⟩ | ⟨⟨⟩⟩
  · simp only [basic,maps]
    constructor <;> linarith only [hx.1,hx.2]
  · simp only [basic,maps]
    constructor <;> linarith only [hx.1,hx.2]
  exact ⟨by change 0 ≤ H x; linarith only [(H_bounds hx).1],(H_bounds hx).2⟩

theorem spell_forward (w : List Base) : MapsTo (spell w) Line.segment Line.segment := by
  intro z hz
  induction w with
  | nil => exact hz
  | cons a w ih =>
    rw [spell_cons]
    exact ⟨(basic_bounds a ih).1,(basic_bounds a ih).2.trans (by norm_num)⟩

theorem proper (a : Base) (u : List Base) : spell (a :: u) 1 < 1 :=
  lt_of_le_of_lt (basic_bounds a (spell_forward u endpoint)).2 (by norm_num)

theorem spell_injective : Function.Injective (fun w : List Base => spell w 1) := by
  intro u
  induction u with
  | nil =>
    rintro (_ | ⟨a,v⟩) h
    · rfl
    · exact False.elim ((proper a v).ne h.symm)
  | cons a u ih =>
    rintro (_ | ⟨b,v⟩) h
    · exact False.elim ((proper a u).ne h)
    have e := decode_basic a (spell_forward u endpoint)
    have d := decode_basic b (spell_forward v endpoint)
    have ab : a = b := e.1.symm.trans ((congrArg first h).trans d.1)
    have uv : u = v := ih (e.2.symm.trans ((congrArg peel h).trans d.2))
    rw [ab,uv]

def products (n : ℕ) := originalLabel maps Line.segment n

theorem products_iff (n : ℕ) (x y : Tape) :
    x ∈ (products n).atPoint y ↔ expanded n x = expanded n y := by
  rw [products,History.Reporting.product_cells]
  constructor
  · intro e
    apply spell_injective
    simpa only [product_spell] using e endpoint
  intro e z _
  rw [product_spell,product_spell,e]

theorem spelling (n : ℕ) : (words (Bool ⊕ Bool) n).refines (products n) := by
  intro x y h
  apply (History.Reporting.product_cells ..).mpr
  exact fun _ _ => congrFun (maps_agree maps n h) _

def readBase : ℕ → ℝ → List Base
  | 0, _ => []
  | n+1, z => first z :: readBase n (peel z)

theorem readBase_spell (u : List Base) {z : ℝ} (hz : z ∈ Line.segment) :
    readBase u.length (spell u z) = u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨head,tail⟩ := decode_basic a (spell_forward u hz)
    rw [List.length_cons,readBase,spell_cons,head,tail,ih]

theorem point_product (n : ℕ) (x : Tape) :
    point maps x = composeMaps maps n x (point maps (shift n x)) := by
  induction n with
  | zero =>
    have e : shift (0:ℤ) x = x := by funext i; simp [shift]
    rw [Nat.cast_zero,e]
    rfl
  | succ n ih =>
    have e : shift (↑(n+1:ℕ)) x = shift 1 (shift n x) := by
      funext i
      simp only [shift]
      congr 1
      omega
    have atN : shift n x 0 = x n := by simp [shift]
    rw [ih,point_step (shift n x),atN,e]
    rfl

/-- Arbitrarily long initial segments of the expanded future are read from the point. -/
theorem read_future (n : ℕ) (x : Tape) :
    readBase (expanded n x).length (point maps x) = expanded n x := by
  rw [point_product n x,product_spell]
  exact readBase_spell _ (point_mem _)

end CutOverlaps.Renewal
end

/-! Pointwise decoding at each expanded position. For a finite product, just the untyped positions of the markers suffice to put the binary sequence back in its original places. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Renewal

local notation "Sym" => Bool ⊕ Bool
local notation "Tape" => Path (Bool ⊕ Bool)
local notation "Base" => Bool ⊕ Unit

open Line Components

variable {x y : Tape} {n j : ℕ}

def stream (x : Tape) (j : ℕ) : Base :=
  (expanded (j+1) x)[j]'((Nat.lt_succ_self j).trans_le (expanded_length (j+1) x).1)

def readStream (z : ℝ) (j : ℕ) : Base := first (peel^[j] z)

private theorem readBase_get (z : ℝ) (n : ℕ) {j : ℕ} (h : j < n) :
    (readBase n z)[j]? = some (readStream z j) := by
  induction n generalizing z j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [readBase,List.getElem?_cons_succ,ih _ (Nat.lt_of_succ_lt_succ h)]
      rfl

theorem readStream_eq (x : Tape) : readStream (point maps x) = stream x := by
  funext j
  have h := readBase_get (point maps x) _ ((Nat.lt_succ_self j).trans_le
    (expanded_length (j+1) x).1)
  rw [read_future,List.getElem?_eq_getElem ((Nat.lt_succ_self j).trans_le
    (expanded_length (j+1) x).1)] at h
  exact Option.some.inj h.symm

theorem readStream_measurable : Measurable readStream := by
  have m : Measurable first := by
    unfold first
    exact Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iic measurable_const measurable_const)
  exact measurable_pi_lambda _ fun j => m.comp (peel_measurable.iterate j)

def binary (w : List Base) : List Bool := w.filterMap (Sum.elim some (fun _ => none))

def bitAt (x : Tape) (i : ℕ) : Option Bool := Sum.elim some (fun _ => none) (x i)

theorem binary_succ (x : Tape) (n : ℕ) :
    binary (expanded (n+1) x) = binary (expanded n x) ++ (bitAt x n).toList := by
  rw [expanded,binary,binary,List.filterMap_append]
  unfold bitAt
  rcases x n with v | ⟨_ | _⟩ <;> rfl

theorem binary_at (same : binary (expanded n x) = binary (expanded n y))
    (mask : ∀ i : ℕ, i < n → (bitAt x i = none ↔ bitAt y i = none)) (j : ℕ) (lt : j < n) :
    bitAt x j = bitAt y j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [binary_succ,binary_succ] at same
    have m := mask n (Nat.lt_succ_self n)
    have step : binary (expanded n x) = binary (expanded n y) ∧ bitAt x n = bitAt y n := by
      cases h : bitAt x n <;> cases h' : bitAt y n <;>
        simp [h,h'] at m same ⊢
      · exact same
      exact same
    rcases (Nat.lt_succ_iff.mp lt).eq_or_lt with rfl | l
    · exact step.2
    exact ih step.1 (fun i hi => mask i (Nat.lt_succ_of_lt hi)) l

theorem bits_of_positions (same : x ∈ (products n).atPoint y)
    (mask : ∀ i : ℕ, i < n → (bitAt x i = none ↔ bitAt y i = none)) (j : ℕ) (lt : j < n) :
    bitAt x j = bitAt y j :=
  binary_at (congrArg binary ((products_iff n x y).mp same)) mask j lt

end CutOverlaps.Renewal
end
