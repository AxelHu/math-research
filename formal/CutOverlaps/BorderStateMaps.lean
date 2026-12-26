import CutOverlaps.BorderDigits
import CutOverlaps.JunctionRotations
import CutOverlaps.JunctionSeparation
import CutOverlaps.JunctionSupport

/-! Knowing the hidden state at a site recovers the entire record letter,
including the error offset and digit whenever there is a nonzero offset. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N : ℕ} [NeZero m] {P : Finset (Record.Code N)}

def parse (s : Fin m) (u : Noise m k B) : R m k B :=
  if h : u.1-s = 0 then none else some (⟨u.1-s,h⟩,u.2)

def inferRecord (s : Fin m) (x : A m k B P) : Letter m k B N :=
  (code x,(payload x).bind (parse s))

theorem parse_printed (u : Noise m k B) (r : R m k B) : parse u.1 (printed u r) = r := by
  rcases r with _|⟨t,j,d⟩
  · simp [printed,parse]
  simp [printed,parse,t.property]

theorem infer_emit {x : Letter m k B N} (u : Noise m k B) (s : Fin m)
    (h : Record.legal none P x) :
    inferRecord u.1 (emit P x u s) = x := by
  by_cases g : x.1 ∈ P
  · simp [inferRecord,code,payload,emit,g]
    exact Prod.ext rfl (h g).symm
  simp [inferRecord,code,payload,emit,g,parse_printed]

def readPast (x : Stream (A m k B P)) : Stream (Letter m k B N) :=
  fun n => inferRecord (debt x (n+1) + leftState x) (x n)

def readFuture (x : Stream (A m k B P)) : Stream (Letter m k B N) :=
  fun n => inferRecord (rightState x - debt x n) (x n)

theorem readPast_m : Measurable (readPast (m := m) (k := k) (B := B) (P := P)) :=
  measurable_pi_iff.mpr fun n =>
    (measurable_of_countable (Function.uncurry inferRecord)).comp
      (((debt_m (n+1)).add left_m).prodMk (measurable_pi_apply n))

theorem readFuture_m : Measurable (readFuture (m := m) (k := k) (B := B) (P := P)) :=
  measurable_pi_iff.mpr fun n =>
    (measurable_of_countable (Function.uncurry inferRecord)).comp
      ((right_m.sub (debt_m n)).prodMk (measurable_pi_apply n))

theorem readPast_eq (z : Tracks m k B N) (h : leftState (past (observe P z)) = (z.2 0).1)
    (legal : ∀ i, Record.legal none P (z.1 i)) : readPast (past (observe P z)) = past z.1 := by
  funext n
  rw [readPast,h,backward,sub_add_cancel,Nat.cast_succ,neg_add,←sub_eq_add_neg]
  exact infer_emit _ _ (legal _)

theorem readFuture_eq (z : Tracks m k B N) (h : rightState (future (observe P z)) = (z.2 0).1)
    (legal : ∀ i, Record.legal none P (z.1 i)) :
    readFuture (future (observe P z)) = future z.1 := by
  funext n
  rw [readFuture,h,forward,sub_sub_cancel,future_at,future_at]
  exact infer_emit _ _ (legal _)

end CutOverlaps.History.Junction.Border
end

/-! The selected sites form a random finite set of exactly known mean
cardinality. Enumerating them enables a single resampling step. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

namespace Sites
variable {m k B N : ℕ} [NeZero m] (P : Finset (Record.Code N)) (j : Fin m → Fin k)
    (n : ℕ) (x : SideInfo m k B N)

def indices := Finset.univ.filter (fun i : Fin n => x ∈ selected P j i.val)
abbrev count := (indices P j n x).card
def index (i : Fin (count P j n x)) : Fin n := ((indices P j n x).equivFin.symm i).val
def place (i : Fin (count P j n x)) : ℤ := (index P j n x i).val

theorem chosen (i : Fin (count P j n x)) : x ∈ selected P j (place P j n x i) :=
  (Finset.mem_filter.mp ((indices P j n x).equivFin.symm i).property).2

theorem distinct : Function.Injective (place P j n x) := by
  intro i k h
  apply (indices P j n x).equivFin.symm.injective
  exact Subtype.ext (Fin.ext (Int.ofNat_inj.mp h))

theorem as_sum :
    (count P j n x : ℝ) = ∑ i : Fin n, (selected P j i.val).indicator (fun _ => (1:ℝ)) x := by
  simp only [count,indices,Finset.natCast_card_filter,Set.indicator]

variable [NeZero k] (p : Law (Letter m k B N))

theorem count_integrable :
    Integrable (fun y => (count P j n y:ℝ)) (sideLaw p) := by
  simp only [as_sum]
  exact integrable_finset_sum _ fun i _ => (integrable_const _).indicator (selected_m _ _ _)

theorem expected :
    (∫ y, (count P j n y:ℝ) ∂sideLaw p) = n * (p.μ.real (good P) / k) := by
  simp only [as_sum]
  rw [integral_finset_sum _ (fun i _ => (integrable_const _).indicator (selected_m _ _ _))]
  simp only [integral_indicator (selected_m _ _ _),setIntegral_const,smul_eq_mul,mul_one,
    density,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end Sites
end CutOverlaps.History.Junction.Border
end

/-! The alphabet consists of distinct similarities. The common digit is
read off the common coordinate. A non-gate symbol has one strictly
positive transverse coordinate, which records its whole payload. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N a : ℕ} {P : Finset (Record.Code N)}

def stretch (B : ℕ) : ℝ := ((B:ℝ)+1)⁻¹

theorem stretch_pos (B : ℕ) : 0 < stretch B := by unfold stretch; positivity

def digit (z : Fin B) : ℝ := z.val+1

theorem digit_pos (z : Fin B) : 0 < digit z := by unfold digit; positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Axes
variable (F : Axes m k E)

def vector : Option (Noise m k B) → E
  | none => 0
  | some (s,j,z) => digit z • F.side s j

def offset (x : A m k B P) : E :=
  ((code x).val:ℝ) • F.star + F.vector (payload x)

theorem read_star (u : Option (Noise m k B)) : F.repr (F.vector u) none = 0 := by
  rcases u with _|⟨s,j,z⟩
  · simp [vector]
  · simp [vector,side]

theorem vector_ne (s : Fin m) (j : Fin k) (z : Fin B) :
    F.vector (some (s,j,z)) ≠ 0 :=
  smul_ne_zero (digit_pos z).ne' (F.orthonormal.ne_zero (some (s,j)))

theorem vector_injective : Function.Injective (F.vector (B := B)) := by
  rintro (_|⟨s,j,z⟩) (_|⟨t,l,w⟩) e
  · rfl
  · exact (F.vector_ne t l w e.symm).elim
  · exact (F.vector_ne s j z e).elim
  have v := congrArg (fun x => F.repr x (some (s,j))) e
  by_cases h : (s,j) = (t,l)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    have eq : digit z = digit w := by
      simpa [vector,side,PiLp.single_apply] using v
    have zw : z = w := Fin.ext (by exact_mod_cast add_right_cancel eq)
    rw [zw]
  have dz : digit z = 0 := by
    simpa [vector,side,PiLp.single_apply,h,Ne.symm h] using v
  exact ((digit_pos z).ne' dz).elim

theorem read_code (x : A m k B P) : F.repr (F.offset x) none = (code x).val := by
  simp [offset,star,read_star]

variable [NeZero m]
variable (h : Scale m k N B a) (P : Finset (Record.Code N))

def maps : SimInput (A m k B P) E where
  b x := stretch B • F.offset x
  U x := F.turn (delta x)
  r _ := ratio B a
  pos _ := h.positive
  small _ := h.small

theorem injective [NeZero k] : Function.Injective (F.maps h P).f := by
  intro x y eq
  have off := congrArg (fun f : E ≃ᵃ[ℝ] E => f (0:E)) eq
  simp only [SimInput.act,map_zero,smul_zero,add_zero] at off
  have e : F.offset x = F.offset y := smul_right_injective E (stretch_pos B).ne' off
  have c : code x = code y := Fin.ext (Nat.cast_injective (R := ℝ)
    ((F.read_code x).symm.trans ((congrArg (fun u => F.repr u none) e).trans (F.read_code y))))
  have v : payload x = payload y := by
    apply F.vector_injective
    rw [offset,offset,c] at e
    exact add_left_cancel e
  have d : delta x = delta y := by
    apply F.faithful
    ext z
    have hz := congrArg (fun f : E ≃ᵃ[ℝ] E => f z) eq
    simp only [SimInput.act,off,add_right_inj] at hz
    exact smul_right_injective E h.positive.ne' hz
  exact Prod.ext d (Subtype.ext (Prod.ext c v))

end Axes
end CutOverlaps.History.Junction.Border
end

/-! A single pair of measurable decoders, valid simultaneously for the two
half-lines and their records. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}

structure Readers (P : Finset (Record.Code N)) (m k B : ℕ)
    [NeZero m] [NeZero k] [NeZero B] where
  left : Stream (A m k B P) → Fin m
  right : Stream (A m k B P) → Fin m
  pastRecord : Stream (A m k B P) → Stream (Letter m k B N)
  futureRecord : Stream (A m k B P) → Stream (Letter m k B N)
  left_m : Measurable left
  right_m : Measurable right
  pastRecord_m : Measurable pastRecord
  futureRecord_m : Measurable futureRecord

theorem readers (o : Data m k B N J ε τ χ Ω) (high : 1/(N:ℝ) + 2*τ < 1/2) :
    ∃ d : Readers o.P m k B, ∀ᵐ z ∂input o.p,
      d.left (past (observe o.P z)) = (z.2 0).1 ∧
      d.right (future (observe o.P z)) = (z.2 0).1 ∧
      d.pastRecord (past (observe o.P z)) = past z.1 ∧
      d.futureRecord (future (observe o.P z)) = future z.1 := by
  refine ⟨⟨leftState,rightState,readPast,readFuture,left_m,right_m,readPast_m,readFuture_m⟩,?_⟩
  have fst : MeasurePreserving Prod.fst (input o.p) o.p.μ := measurePreserving_fst
  filter_upwards [fst.quasiMeasurePreserving.ae ((frequent o high).and o.allowed)] with z hz
  have l := left_eq z hz.1.2
  have r := right_eq z hz.1.1
  exact ⟨l,r,readPast_eq z l hz.2,readFuture_eq z r hz.2⟩

end CutOverlaps.History.Junction.Border
end

/-! Every visible letter admits an inverse encoding from any specified
starting state. No probability or legal-continuation condition is needed. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}

instance alph_nonempty : Nonempty (A m k B P) :=
  ⟨emit P (⟨0,by omega⟩,none) (0,0,0) 0⟩

def request (s : Fin m) (x : A m k B P) : Noise m k B :=
  (s,((payload x).elim (0,0) Prod.snd))

omit [NeZero k] [NeZero B] in
theorem infer_legal (s : Fin m) (x : A m k B P) :
    Record.legal none P (inferRecord s x) := by
  intro h
  change code x ∈ P at h
  have e : payload x = none := x.2.property.mp h
  simp [inferRecord,e]

theorem reemit (s : Fin m) (x : A m k B P) :
    emit P (inferRecord s x) (request s x) (s-delta x) = x := by
  rcases x with ⟨d,⟨⟨u,y⟩,gate⟩⟩
  change u ∈ P ↔ y = none at gate
  cases y with
  | none =>
    have g := gate.mpr rfl
    simp [emit,inferRecord,request,delta,payload,code,g]
  | some y =>
    have g : u ∉ P := fun h => Option.some_ne_none _ (gate.mp h)
    rcases y with ⟨t,j,a⟩
    by_cases eq : t-s = 0
    · have e := sub_eq_zero.mp eq
      subst t
      simp [emit,inferRecord,request,delta,payload,code,g,parse,printed]
    simp [emit,inferRecord,request,delta,payload,code,g,parse,printed,eq]

end CutOverlaps.History.Junction.Border
end

/-! Expand the visible product. After transport to the initial block, the
common digit and every error term depend only on the record and the
initial state. All the fresh digits lie in just one k-dimensional block. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N a : ℕ} [NeZero m]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Axes
variable (F : Axes m k E)
variable (h : Scale m k N B a) (P : Finset (Record.Code N))

def repair (s : Fin m) (x : Letter m k B N) : E :=
  (x.1.val:ℝ) • F.star + if x.1 ∈ P then 0 else
    match x.2 with
    | none => 0
    | some (t,j,z) => digit z • F.side (s+t.val) j

def fresh (s : Fin m) (x : Letter m k B N) (u : Noise m k B) : E :=
  if correct P x then digit u.2.2 • F.side s u.2.1 else 0

def term (z : Tracks m k B N) (i : ℤ) : E :=
  F.repair P (z.2 0).1 (z.1 i) + F.fresh P (z.2 0).1 (z.1 i) (z.2 i)

theorem transport (s : Fin m) (x : Letter m k B N) (u : Noise m k B) (v : Fin m) :
    F.turn (s-u.1) (F.offset (emit P x u v)) = F.repair P s x + F.fresh P s x u := by
  rcases x with ⟨c,_|⟨t,j,z⟩⟩ <;> by_cases gate : c ∈ P
  all_goals
    simp [offset,code,payload,emit,printed,vector,turn_star,turn_side,repair,fresh,
      correct,gate,←add_assoc]

theorem expand (z : Tracks m k B N) (n : ℕ) :
    points (F.maps h P).f (chunk n (observe P z)) 0 =
      stretch B • ∑ i : Fin n, ratio B a ^ i.val • F.term P z i.val := by
  let s := fun i : ℕ => F.turn (z.2 i).1
  have step (i : ℕ) (_hi : i < n) :
      (F.maps h P).U (observe P z i) = s i * (s (i+1))⁻¹ := by
    simp only [maps,delta,observe,emit,s,Nat.cast_add,Nat.cast_one,turn_sub]
  rw [Peel.expand _ (r := ratio B a) (fun _ => rfl) _ s step,map_zero,smul_zero,add_zero,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [s,maps,observe,Nat.cast_zero,←turn_sub,map_smul,transport,term]
  exact smul_comm _ _ _

end Axes
end CutOverlaps.History.Junction.Border
end

/-! Lift any visible word to a legal record word and a noise prefix one
letter longer. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}

namespace Prefix
variable {n : ℕ} (w : Word (A m k B P) n)

def states : ℕ → Fin m
  | 0 => 0
  | i+1 => states i - if h : i < n then delta (w ⟨i,h⟩) else 0

def record : Word (Letter m k B N) n :=
  fun i => inferRecord (states w i.val) (w i)

def noise (i : ℤ) : Noise m k B :=
  if h : i.toNat < n then request (states w i.toNat) (w ⟨i.toNat,h⟩)
  else (states w i.toNat,0,0)

omit [NeZero k] [NeZero B] in
theorem legal (i : Fin n) : Record.legal none P (record w i) :=
  infer_legal _ _

theorem noise_at (i : Fin n) : noise w i.val = request (states w i.val) (w i) := by
  simp [noise,i.isLt]

theorem noise_state (i : ℕ) : (noise w i).1 = states w i := by
  unfold noise
  split <;> simp [request]

theorem hit (z : Tracks m k B N) (r : block 0 n z.1 = record w)
    (u : ∀ i : ℕ, i ≤ n → z.2 i = noise w i) : block 0 n (observe P z) = w := by
  funext i
  have hx := congrFun r i
  simp only [block,record,Nat.cast_zero,zero_add] at hx
  simp only [block,Nat.cast_zero,zero_add,observe,hx]
  rw [u i.val i.isLt.le,noise_at,←Nat.cast_succ,u (i.val+1) i.isLt,noise_state,
    states,dif_pos i.isLt]
  exact reemit _ _

end Prefix
end CutOverlaps.History.Junction.Border
end

/-! A line surviving in the quotient suffices for an exact reading.
When all transverse directions vanish, the common digits are recovered
without any side information. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N a : ℕ} [NeZero m]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Axes
variable (F : Axes m k E)
variable (h : Scale m k N B a) (P : Finset (Record.Code N))

variable {V : Submodule ℝ E} {n : ℕ}

theorem modular {w : E} (live : w ∉ V)
    (x y : Tracks m k B N) (u v : Fin n → Fin (B+1))
    (along : ∀ i : Fin n, F.term P x i.val - F.term P y i.val -
      (((u i).val:ℝ) • w - ((v i).val:ℝ) • w) ∈ V)
    (e : points (F.maps h P).f (chunk n (observe P x)) 0 -
      points (F.maps h P).f (chunk n (observe P y)) 0 ∈ V) : u = v := by
  rw [F.expand h P,F.expand h P,←smul_sub] at e
  exact Radix.modular h.coprime live u v
    (x := fun i => F.term P x i.val) (y := fun i => F.term P y i.val)
    along ((Submodule.smul_mem_iff _ (stretch_pos B).ne').mp e)

theorem side_terms (ht : ∀ t j, F.side t j ∈ V)
    (x : Tracks m k B N) (i : ℤ) :
    F.term P x i - ((x.1 i).1.val:ℝ) • F.star ∈ V := by
  have r : F.repair P (x.2 0).1 (x.1 i) - ((x.1 i).1.val:ℝ) • F.star ∈ V := by
    rw [repair,add_sub_cancel_left]
    split
    · exact V.zero_mem
    split
    · exact V.zero_mem
    · exact V.smul_mem _ (ht _ _)
  have t : F.fresh P (x.2 0).1 (x.1 i) (x.2 i) ∈ V := by
    rw [fresh]
    split
    · exact V.smul_mem _ (ht _ _)
    · exact V.zero_mem
  rw [term,add_sub_right_comm]
  exact V.add_mem r t

theorem read_common (ht : ∀ t j, F.side t j ∈ V) (live : F.star ∉ V)
    (x y : Tracks m k B N)
    (e : points (F.maps h P).f (chunk n (observe P x)) 0 -
      points (F.maps h P).f (chunk n (observe P y)) 0 ∈ V) :
    ∀ i : Fin n, (x.1 i.val).1 = (y.1 i.val).1 := by
  have z := F.modular h P live x y (fun i : Fin n => Fin.castLE h.long (x.1 i.val).1)
    (fun i => Fin.castLE h.long (y.1 i.val).1) (fun i => ?_) e
  · exact fun i => Fin.ext (congrArg (@Fin.val (B+1)) (congrFun z i))
  · rw [sub_sub_sub_comm]
    exact V.sub_mem (F.side_terms P ht _ _) (F.side_terms P ht _ _)

end Axes
end CutOverlaps.History.Junction.Border
end

/-! Every raw visible cylinder has positive mass under the observed law. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}

omit [NeZero m] [NeZero k] [NeZero B] in
theorem draw_pos (x : Noise m k B) : draw m k B {x} ≠ 0 := by
  rcases x with ⟨s,j,d⟩
  rw [draw,←singleton_prod_singleton,Measure.prod_prod,
    ←singleton_prod_singleton,Measure.prod_prod,Digit.single,Digit.single,Digit.single]
  simp [one_div,ENNReal.inv_eq_zero]

theorem possible (o : Data m k B N J ε τ χ Ω) {n : ℕ} (w : Word (A m k B o.P) n) :
    0 < input o.p {z | block 0 n (observe o.P z) = w} := by
  let I := (Finset.range (n+1)).image (fun i : ℕ => (i:ℤ))
  let T := (I : Set ℤ).pi (fun i => {Prefix.noise w i})
  have pos : 0 < Line.independent (draw m k B) T := by
    rw [Line.independent,show T = (I : Set ℤ).pi (fun i => {Prefix.noise w i}) from rfl,
      Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
    exact bot_lt_iff_ne_bot.mpr (Finset.prod_ne_zero_iff.mpr (fun _ _ => draw_pos _))
  have v := o.full n (Prefix.record w) (Prefix.legal w)
  have joint : 0 < input o.p ({x | block 0 n x = Prefix.record w} ×ˢ T) := by
    rw [input,Measure.prod_prod]
    exact bot_lt_iff_ne_bot.mpr (mul_ne_zero v.ne' pos.ne')
  refine joint.trans_le (measure_mono ?_)
  intro z hz
  apply Prefix.hit w z hz.1
  intro i hi
  exact hz.2 _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩)

theorem full (o : Data m k B N J ε τ χ Ω) {p : Law (A m k B o.P)}
    (realize : MeasurePreserving (observe o.P) (input o.p) p.μ) : Cost.Full p := by
  intro w
  rw [←realize.map_eq,Measure.map_apply realize.measurable (chunk_m _ (· = w))]
  apply ne_of_gt
  refine (possible o w.get).trans_le (measure_mono ?_)
  intro z hz
  change chunk w.length (observe o.P z) = w
  rw [←Scheme.letters,hz,List.ofFn_get]

end CutOverlaps.History.Junction.Border
end

/-! For given side information, the fresh symbols at the selected sites
are the only unknowns. Every difference is supported on a single line. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N a : ℕ} [NeZero m]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Axes
variable (F : Axes m k E)
variable (h : Scale m k N B a) (P : Finset (Record.Code N))

theorem reveal {V : Submodule ℝ E} {j : Fin m → Fin k}
    (live : ∀ s, F.side s (j s) ∉ V)
    (x : SideInfo m k B N) (n : ℕ) (u v : Path (Fin B))
    (same : ∀ i : Fin n, x ∉ Sites.selected P j i.val → u i.val = v i.val)
    (e : points (F.maps h P).f (chunk n (observe P (assemble x u))) 0 -
      points (F.maps h P).f (chunk n (observe P (assemble x v))) 0 ∈ V) :
    ∀ i : Fin n, u i.val = v i.val := by
  have eq := F.modular h P (live (x.2.1 0)) (assemble x u) (assemble x v)
    (fun i : Fin n => (u i.val).castSucc) (fun i => (v i.val).castSucc) (fun i => ?_) e
  · exact fun i => Fin.ext (congrArg (@Fin.val (B+1)) (congrFun eq i))
  · simp only [term,assemble,Sharp.zipper,add_sub_add_left_eq_sub,Fin.val_castSucc]
    by_cases atSite : x ∈ Sites.selected P j i.val
    · simp only [fresh,if_pos atSite.1,atSite.2,digit,add_smul,add_sub_add_right_eq_sub,
        sub_self,V.zero_mem]
    simp only [same i atSite,sub_self,V.zero_mem]

end Axes
end CutOverlaps.History.Junction.Border
end

/-! Full affine span is witnessed by pairs with a common rotation. A
stable quotient either kills all transverse directions or leaves a
surviving direction in the zero block. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N a : ℕ} [NeZero m] [NeZero k] [NeZero B]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

namespace Axes
variable (F : Axes m k E)
variable (h : Scale m k N B a) (P : Finset (Record.Code N))

theorem spans (two : P.card = 2) : Cost.Spans (F.maps h P) := by
  let g := F.maps h P
  let x : Path (A m k B P) := fun _ => Classical.arbitrary _
  let L := affineSpan ℝ (range g.Y)
  have ne : (L : Set E).Nonempty := ⟨g.Y x,subset_affineSpan ℝ _ (mem_range_self x)⟩
  have diff (u v : A m k B P) (e : delta u = delta v) : F.offset u - F.offset v ∈ L.direction := by
    have hit (w : A m k B P) :
        stretch B • F.offset w + ratio B a • F.turn (delta w) (g.Y x) ∈ L :=
      subset_affineSpan ℝ _ (Cost.insert_point g [w] x)
    have d := AffineSubspace.vsub_mem_direction (hit u) (hit v)
    rw [vsub_eq_sub,e,add_sub_add_right_eq_sub,←smul_sub] at d
    exact (Submodule.smul_mem_iff _ (stretch_pos B).ne').mp d
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty ne).mp
  apply F.spread
  · obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp (show 1 < P.card by omega)
    have d := diff (0,⟨(u,none),by simp [hu]⟩) (0,⟨(v,none),by simp [hv]⟩) rfl
    simp only [offset,code,payload,vector,add_zero,←sub_smul] at d
    exact (Submodule.smul_mem_iff _ (sub_ne_zero.mpr (show (u.val:ℝ) ≠ v.val by
      exact fun e => ne (Fin.ext (Nat.cast_injective e))))).mp d
  · intro s j
    obtain ⟨u,_,hu⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show P.card < (Finset.univ : Finset (Record.Code N)).card by
        rw [Finset.card_univ,Fintype.card_fin]; omega)
    let w (z : Fin B) : A m k B P := (0,⟨(u,some (s,j,z)),by simp [hu]⟩)
    let z : Fin B := ⟨1,by have := h.two; omega⟩
    have d := diff (w z) (w 0) rfl
    simp only [offset,code,payload,w,vector,add_sub_add_left_eq_sub,←sub_smul] at d
    exact (Submodule.smul_mem_iff _ (show digit z - digit (0 : Fin B) ≠ 0 by
      norm_num [digit,z])).mp d

variable [MeasurableSpace E] [BorelSpace E]

theorem split {p : Law (A m k B P)} {V : Submodule ℝ E}
    (s : (F.maps h P).system.stable p V) (bad : V ≠ ⊤) :
    (∃ j, F.side 0 j ∉ V) ∨ ((∀ t j, F.side t j ∈ V) ∧ F.star ∉ V) := by
  by_cases all : ∀ j, F.side 0 j ∈ V
  · right
    have ht (t : Fin m) (j : Fin k) : F.side t j ∈ V := by
      let x := (Classical.arbitrary (A m k B P)).2
      have r : direction ((F.maps h P).f (t,x)) V = V := s.2 _
      rw [←r,SimInput.rotation]
      exact Submodule.mem_map.mpr ⟨F.side 0 j,all j,(F.turn_side t 0 j).trans (by rw [add_zero])⟩
    exact ⟨ht,fun hc => bad (F.spread V hc ht)⟩
  · exact Or.inl (not_forall.mp all)

end Axes
end CutOverlaps.History.Junction.Border
end

/-! The hidden state is a function of the actual maximal common variable.
Read this function at each endpoint, without assuming that any chosen
labelling agrees literally with the extension's state numbers. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ χ : ℝ} {Ω : ℝ → ℝ} {P : Finset (Record.Code N)}

variable (o : Data m k B N J ε τ χ Ω) {p : Law (A m k B o.P)}
    (realize : MeasurePreserving (observe o.P) (input o.p) p.μ)

def Identifies (p : Law (A m k B o.P)) (b : ℕ → Fin m) : Prop :=
  ∀ᵐ z ∂input o.p, b (p.state (observe o.P z)) = (z.2 0).1

include realize in
theorem labels (high : 1/(N:ℝ) + 2*τ < 1/2) :
    ∃ b : ℕ → Fin m, Identifies o p b := by
  obtain ⟨d,hd⟩ := readers o high
  have agree : ∀ᵐ x ∂p.μ, d.left (past x) = d.right (future x) := by
    rw [←realize.map_eq]
    refine (ae_map_iff realize.measurable.aemeasurable
      (measurableSet_eq_fun (d.left_m.comp past_m) (d.right_m.comp future_m))).mpr ?_
    exact hd.mono fun _ h => h.1.trans h.2.1.symm
  obtain ⟨b,e⟩ := p.factor d.left_m d.right_m agree
  exact ⟨b,(hd.and (realize.quasiMeasurePreserving.ae e)).mono fun _ h =>
    h.2.symm.trans h.1.1⟩

variable {o} {b : ℕ → Fin m}

theorem Identifies.at_time (hb : Identifies o p b) (n : ℕ) :
    ∀ᵐ z ∂input o.p, b (p.state (shift n (observe o.P z))) = (z.2 n).1 := by
  have move : MeasurePreserving (Prod.map (shift n) (shift n)) (input o.p) (input o.p) :=
    (o.p.moves n).prod ⟨measurable_shift _,Line.independent_shift _ _⟩
  have e (z : Tracks m k B N) :
      observe o.P (Prod.map (shift n) (shift n) z) = shift n (observe o.P z) := by
    funext i
    simp [observe,shift,add_right_comm]
  filter_upwards [move.quasiMeasurePreserving.ae hb] with z hz
  rw [e] at hz
  simpa only [Prod.map_snd,shift,zero_add] using hz

include realize in
theorem Identifies.increment (hb : Identifies o p b) :
    ∀ᵐ x ∂p.μ, delta (x 0) = b (p.state x) - b (p.state (shift 1 x)) := by
  have a := (measurable_of_countable b).comp p.state_m
  rw [←realize.map_eq]
  refine (ae_map_iff realize.measurable.aemeasurable (measurableSet_eq_fun
    ((measurable_of_countable delta).comp (measurable_pi_apply 0))
    (a.sub (a.comp (measurable_shift 1))))).mpr ?_
  filter_upwards [hb,hb.at_time 1] with z hz he
  rw [Nat.cast_one] at he
  simp only [Function.comp_apply,hz,he]
  simp [observe,delta,emit]

include realize in
theorem Identifies.edge (hb : Identifies o p b)
    {s t : ℕ} {u : A m k B o.P} (e : p.edge s u t) :
    delta u = b s - b t := by
  obtain ⟨x,hx,hy,eq,ok⟩ := p.forward e (hb.increment realize)
  simp only [List.length_singleton,chunk_one,List.cons.injEq,and_true] at eq
  rw [show p.state x = s from hx,show p.state (shift 1 x) = t by
    simpa only [Law.cell,mem_setOf_eq,List.length_singleton,Nat.cast_one] using hy,eq] at ok
  exact ok

end CutOverlaps.History.Junction.Border
end

/-! Decode the common word from the actual quotient observable. Its
entropy rate is exactly the specified Lyapunov exponent. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Border
open CutOverlaps.History.Tail
attribute [local instance] Digit.flat_prob

variable {m k B N a J : ℕ} [NeZero m] [NeZero k] [NeZero B]
    {ε τ : ℝ} {Ω : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Axes
variable (F : Axes m k E)
variable (h : Scale m k N B a) (o : Data m k B N J ε τ (exponent B a) Ω)
    {p : Law (A m k B o.P)}
    (realize : MeasurePreserving (observe o.P) (input o.p) p.μ)
    (carrier : (F.maps h o.P).system.carrier p = ⊤) {V : Submodule ℝ E}

include realize carrier

theorem common_cost (ht : ∀ t j, F.side t j ∈ V) (live : F.star ∉ V) (n : ℕ) :
    Tail.Record.cost o.p n ≤ (F.maps h o.P).system.entropy p V n := by
  have fst : MeasurePreserving Prod.fst (input o.p) o.p.μ := measurePreserving_fst
  let S := (F.maps h o.P).system
  rw [Tail.Record.cost,Similarities.entropy,←Report.h_pull fst,←Report.h_pull realize]
  refine mul_le_mul_of_nonneg_right (Report.finer
    (Report.cost_pull realize (Peel.paid p S V n)) ?_).2 log_two_pos.le
  refine ae_of_all _ fun x => ae_of_all _ fun y e => ?_
  have u := (S.observe_eq p V n (observe o.P y) (observe o.P x)).mp e 0
    (show (0:E) ∈ (F.maps h o.P).system.carrier p by
      rw [carrier]; exact AffineSubspace.mem_top _ _ _)
  funext i
  change (block 0 n y.1 i).1 = (block 0 n x.1 i).1
  simpa [block] using F.read_common h o.P ht live y x u i

theorem common_speed (ht : ∀ t j, F.side t j ∈ V) (live : F.star ∉ V)
    (s : (F.maps h o.P).system.stable p V) :
    exponent B a ≤ (F.maps h o.P).system.speed p V :=
  le_of_tendsto_of_tendsto o.rate (Peel.speed carrier s) (Eventually.of_forall fun n =>
    div_le_div_of_nonneg_right (F.common_cost h o realize carrier ht live n) (Nat.cast_nonneg n))

end Axes
end CutOverlaps.History.Junction.Border
end
