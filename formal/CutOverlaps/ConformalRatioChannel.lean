import CutOverlaps.ConformalCuts
import CutOverlaps.ConformalDeficit

/-! Product identities for the finite alphabet and the original cylinder coordinates. The empty word acts as the identity. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology
namespace Pulse
variable {Ω : Set E} {f : A → Lift E} {o x y z : E} {j n m b l : ℕ}

def word (f : A → Lift E) {n : ℕ} (w : Word A n) := product f (List.ofFn w)

theorem list_word (w : List A) (h : w.length = n) :
    ∃ v : Word A n, List.ofFn v = w := by
  subst n
  exact ⟨w.get,List.ofFn_get w⟩

theorem lists (u : Word A j) (v : Word A l) :
    List.ofFn (Fin.append u v) = List.ofFn u ++ List.ofFn v := by
  rw [List.ofFn_add]
  have t : (fun i : Fin j => Fin.append u v (Fin.castLE (Nat.le_add_right j l) i)) = u :=
    funext fun i => Fin.append_left u v i
  rw [t]
  simp only [Fin.append_right]

theorem joined (f : A → Lift E) (u : Word A j) (v : Word A l) :
    word f (Fin.append u v) = word f u * word f v := by
  rw [word,lists,product_append]
  rfl

theorem segment (j l : ℕ) (w : Path A) :
    block 0 (j+l) w = Fin.append (block 0 j w) (block j l w) := by
  change w ∈ cylinder 0 (Fin.append (block 0 j w) (block j l w))
  rw [←Step.followed]
  exact ⟨rfl,rfl⟩

theorem further (f : A → Lift E) (P : Word A j) (v : Word A l) (h : j+l ≤ b)
    {w : Path A} (hw : w ∈ cylinder 0 P ∩ cylinder j v) :
    ∃ t : Word A (b-(j+l)), word f (block 0 b w) = word f P * word f v * word f t := by
  rw [Step.followed] at hw
  change block 0 (j+l) w = _ at hw
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left,segment (j+l),joined,hw,joined]
  exact ⟨_,rfl⟩

theorem value_mul {F G : Lift E} (g : G.den x ≠ 0) (h : F.den (G.value x) ≠ 0) :
    (F*G).value x = F.value (G.value x) :=
  (F*G).value_eq (by rw [Lift.act_mul,G.finite g,F.finite h])

theorem value_in {F : Lift E} (h : F.forward K) (hx : x ∈ K) : F.value x ∈ K := by
  obtain ⟨y,hy,e⟩ := h x hx
  rwa [F.value_eq e]

theorem inside (q : Core Ω f) (w : Word A n) : (word f w).forward q.I :=
  product_forward _ q.acts _

theorem insideU (q : Core Ω f) (w : Word A n) : (word f w).forward q.U :=
  product_forward _ q.inside_U _

theorem at_word (q : Core Ω f) (w : Word A n) (hx : x ∈ q.I) :
    (word f w).value x ∈ q.I := value_in (inside q w) hx

theorem regular (q : Core Ω f) (w : Word A n) (hx : x ∈ q.I) :
    (word f w).den x ≠ 0 := (word f w).regular (inside q w) hx

theorem value_join (q : Core Ω f) (P : Word A j) (w : Word A n) (hx : x ∈ q.I) :
    (word f (Fin.append P w)).value x = (word f P).value ((word f w).value x) := by
  rw [joined,value_mul (regular q w hx) (regular q P (at_word q w hx))]

theorem motion_join [FiniteDimensional ℝ E] (q : Core Ω f) (P : Word A j)
    (w : Word A n) (hx : x ∈ q.I) :
    (word f (Fin.append P w)).motion x =
      (word f P).motion ((word f w).value x) * (word f w).motion x := by
  rw [joined,Lift.product_motion _ _ (regular q w hx) (regular q P (at_word q w hx))]

theorem diameter (q : Core Ω f) (w : Word A n) (hx : x ∈ q.I) (hy : y ∈ q.I) :
    dist ((word f w).value x) ((word f w).value y) ≤ q.error n := by
  have t := q.c.shrink f q.inner (List.ofFn w) hx hy
    ((word f w).finite (regular q w hx)) ((word f w).finite (regular q w hy))
  rw [List.length_ofFn] at t
  exact t.trans (mul_le_mul_of_nonneg_left (q.c.length _ hx _ hy)
    (mul_nonneg q.c.constant_pos.le (pow_nonneg q.c.ratio_pos.le n)))

end Pulse

end CutOverlaps.Lorentz
end

/-! The one-point derivative scale is sufficient for all stopping arguments. A fixed logarithmic drop bounds the number of levels crossing one letter. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology
namespace Pulse
variable {Ω : Set E} {f : A → Lift E} {o x y z : E} {j n m b l : ℕ}

open Phase Continuations Components

def speed (f : A → Lift E) (z : E) (w : Path A) (j : ℕ) :=
  (word f (block 0 j w)).scale (some z)

theorem scale_seen (f : A → Lift E) (z : E) (j : ℕ) :
    Depends j (fun w => speed f z w j) := by
  intro w v h
  simp only [speed,h]

theorem speed_start (f : A → Lift E) (z : E) (w : Path A) {β : ℝ}
    (u : β ≤ 1) (j : ℕ) (hj : 1 ≤ j) : β * period j < speed f z w 0 := by
  have e : speed f z w 0 = 1 := by
    rw [speed,word,List.ofFn_zero,product]
    exact inv_one
  rw [e]
  have a : period j < 1 := by
    apply (thinner hj).trans_lt
    rw [period,tolerance_nat]
    norm_num
  exact (mul_le_mul_of_nonneg_right u (period_pos _).le).trans_lt (by rw [one_mul]; exact a)

theorem scalar_width (q : Core Ω f) (P : Word A j) (hz : z ∈ q.I)
    (hx : x ∈ q.I) (hy : y ∈ q.I) :
    dist ((word f P).value x) ((word f P).value y) ≤
      q.c.distortion * (word f P).scale (some z) * dist x y := by
  have t : 0 ≤ q.c.distortion * (word f P).scale (some z) :=
    mul_nonneg q.c.distortion_pos.le ((word f P).scale_pos _).le
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg t dist_nonneg)).mp
  rw [(word f P).distance ((word f P).finite (regular q P hx))
    ((word f P).finite (regular q P hy)),mul_pow,sq (q.c.distortion * _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (q.compare (List.ofFn P) hx hz) (q.compare (List.ofFn P) hy hz)
    ((word f P).scale_pos _).le t) (sq_nonneg _)

theorem speed_end (q : Core Ω f) (hz : z ∈ q.I) {β : ℝ} (p : 0 < β) :
    ∃ B : ℕ, 0 < B ∧ ∀ w : Path A, ∀ N u : ℕ, u ≤ N →
      speed f z w (B*(N+1)) ≤ β*period u := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one q.c.ratio_pos.le q.c.ratio_lt
  have c := q.c.constant_pos
  obtain ⟨B,hB,less⟩ := ((eventually_gt_atTop 0).and (h.eventually
    (gt_mem_nhds (lt_min (div_pos p c) (by norm_num : (0:ℝ)<1/2))))).exists
  obtain ⟨a,b⟩ := lt_min_iff.mp less
  refine ⟨B,hB,?_⟩
  intro w N u hu
  have e := q.decay (List.ofFn (block 0 (B*(N+1)) w)) hz
  rw [List.length_ofFn,pow_mul,pow_succ',←mul_assoc] at e
  have m : q.c.constant * q.c.ratio^B ≤ β := by
    rw [mul_comm]
    exact ((lt_div_iff₀ c).mp a).le
  refine e.trans (mul_le_mul m ?_ (pow_nonneg (pow_nonneg q.c.ratio_pos.le _) _) p.le)
  refine le_trans ?_ (thinner hu)
  rw [period,tolerance_nat]
  exact pow_le_pow_left₀ (pow_nonneg q.c.ratio_pos.le _) b.le _

variable [FiniteDimensional ℝ E] [Finite A] [Nonempty A]

theorem drop (q : Core Ω f) (hz : z ∈ q.I) : ∃ D, ∀ w : Path A, Drop (speed f z w) D := by
  obtain ⟨a,p,l⟩ := q.step_lower 1
  obtain ⟨D,d⟩ := pow_unbounded_of_one_lt a⁻¹ (by norm_num : (1:ℝ) < 2)
  refine ⟨D,fun w j => ?_⟩
  let t := block j 1 w
  have r := l (List.ofFn (block 0 j w)) (List.ofFn t) List.length_ofFn z hz z hz
  rw [speed,speed,segment j 1,joined]
  apply le_trans _ (mul_le_mul_of_nonneg_left r (by positivity : (0:ℝ) ≤ 2^D))
  rw [←mul_assoc]
  apply le_mul_of_one_le_left ((word f (block 0 j w)).scale_pos _).le
  exact (inv_mul_cancel₀ p.ne').symm.trans_le (mul_le_mul_of_nonneg_right d.le p.le)

end Pulse

end CutOverlaps.Lorentz
end

/-! The common spelling label retains a fixed number of letters at either end, independent of the input point. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MobiusOverlaps.Cuts Filter Topology
variable {Ω : Set E} {f : A → Lift E} {o : E}
namespace Pulse
open Motion Phase Cells Dictionary
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {x y z : E} {j n m b l N : ℕ}

def head (b : ℕ) (u : Word A m) := (List.ofFn u).take b
def endcap (b : ℕ) (u : Word A m) := (List.ofFn u).reverse.take b

theorem head_join (u : Word A m) (v : Word A n) (h : b ≤ m) :
    head b (Fin.append u v) = head b u := by
  unfold head
  rw [lists,List.take_append_of_le_length (by rwa [List.length_ofFn])]

theorem endcap_join (u : Word A m) (v : Word A n) (h : b ≤ n) :
    endcap b (Fin.append u v) = endcap b v := by
  unfold endcap
  rw [lists,List.reverse_append,
    List.take_append_of_le_length (by rwa [List.length_reverse,List.length_ofFn])]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]

def caps (A : Type*) [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A] (b m : ℕ) :=
  label (fun w : Word A m => (head b w,endcap b w))

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A] in
theorem front (f : A → Lift E) (h : b ≤ m) {u v : Word A m} (same : head b v = head b u) :
    ∃ (t : Word A b) (P Q : Word A (m-b)),
      word f u = word f t * word f P ∧ word f v = word f t * word f Q := by
  obtain ⟨t,et⟩ := list_word (head b u)
    (List.length_take_of_le (by rwa [List.length_ofFn]))
  obtain ⟨P,ep⟩ := list_word ((List.ofFn u).drop b) (show _ = m-b by
    rw [List.length_drop,List.length_ofFn])
  obtain ⟨Q,eq⟩ := list_word ((List.ofFn v).drop b) (show _ = m-b by
    rw [List.length_drop,List.length_ofFn])
  refine ⟨t,P,Q,?_,?_⟩
  · unfold word
    rw [et,ep,←product_append,head,List.take_append_drop]
  · unfold word
    rw [et,←same,eq,←product_append,head,List.take_append_drop]

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A] in
theorem rear (f : A → Lift E) (h : b ≤ m) {u v : Word A m} (same : endcap b v = endcap b u) :
    ∃ (t : Word A b) (P Q : Word A (m-b)),
      word f u = word f P * word f t ∧ word f v = word f Q * word f t := by
  have de (w : Word A m) : (endcap b w).reverse = (List.ofFn w).drop (m-b) := by
    rw [endcap,List.take_reverse,List.reverse_reverse,List.length_ofFn]
  obtain ⟨t,et⟩ := list_word (endcap b u).reverse (show _ = b by
    rw [de,List.length_drop,List.length_ofFn,Nat.sub_sub_self h])
  obtain ⟨P,ep⟩ := list_word ((List.ofFn u).take (m-b))
    (List.length_take_of_le (by rw [List.length_ofFn]; omega))
  obtain ⟨Q,eq⟩ := list_word ((List.ofFn v).take (m-b))
    (List.length_take_of_le (by rw [List.length_ofFn]; omega))
  refine ⟨t,P,Q,?_,?_⟩
  · unfold word
    rw [et,de,ep,←product_append,List.take_append_drop]
  · unfold word
    rw [et,←same,de,eq,←product_append,List.take_append_drop]

theorem caps_equiv {u v : Word A m} :
    v ∈ (caps A b m).atPoint u ↔ head b v = head b u ∧ endcap b v = endcap b u :=
  (Prod.mk.injEq _ _ _ _).to_iff

theorem caps_close (q : Core Ω f) (h : b ≤ m) {u v : Word A m}
    (same : v ∈ (caps A b m).atPoint u) (hx : x ∈ q.I) (hy : y ∈ q.I) :
    dist ((word f u).value x) ((word f v).value y) ≤ q.error b := by
  obtain ⟨t,P,Q,a,c⟩ := front f h (caps_equiv.mp same).1
  rw [a,c,value_mul (regular q P hx) (regular q t (at_word q P hx)),
    value_mul (regular q Q hy) (regular q t (at_word q Q hy))]
  exact diameter q _ (at_word q P hx) (at_word q Q hy)

end Pulse

end CutOverlaps.Lorentz
end

/-! The output data for the derivative law. The observation takes values on the actual finite block, and the same spelling label works for every input. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology
open CutOverlaps.Step CutOverlaps.Phase CutOverlaps.Components
namespace Pulse
open Motion
variable {Ω : Set E} {f : A → Lift E} [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
variable {q : Core Ω f} {e : OrthonormalBasis ι ℝ E} {p : Process A}
variable {α β : ℝ} {k C N : ℕ}

structure Marker (q : Core Ω f) (e : OrthonormalBasis ι ℝ E)
    (p : Process A) (α β : ℝ) (k C N : ℕ) where
  m : ℕ
  length : m ≤ C*N
  ν : Measure (Path A)
  woven : Woven p k ν
  guard : Angles.Screen (ν.map (block 0 m)) (↥q.I) β
  angle : ∀ y, guard.angle y = record e N (fun w => (word f w).motion y.val)
  threshold : guard.t = ((Fintype.card (Motion.Axes ι):ℝ)-α)*N
  small : ∀ w, ∀ v ∈ guard.label.atPoint w, ∀ x ∈ q.I, ∀ y ∈ q.I,
    dist ((word f w).value x) ((word f v).value y) ≤ period (2*N)

variable (m : Marker q e p α β k C N)

instance Marker.prob : IsProbabilityMeasure (m.ν.map (block 0 m.m)) := by
  letI := m.woven.prob
  exact Measure.isProbabilityMeasure_map (measurable_block _ _).aemeasurable

omit [Nonempty A] in
theorem Marker.listed (y : ↥q.I) (s : Set (Word A m.m)) {D : ℕ} (d : 1 ≤ D)
    (sets : ∀ x, ∃ z : E, ‖z‖ = 1 ∧
      ∀ u ∈ m.guard.label.atPoint x ∩ s, ∀ v ∈ m.guard.label.atPoint x ∩ s,
        |(word f u).height y.val - (word f v).height y.val| ≤ D * period N ∧
        dist (((word f u).orth y.val).symm z) (((word f v).orth y.val).symm z) ≤ D * period N) :
    Angles.Listed (m.guard.angle y) m.guard.label s m.guard.t
      (quota E ι D * tolerance (((Fintype.card ι:ℝ)-α)*N)) := by
  rw [m.angle,m.threshold]
  exact Motion.listed e _ _ N α _ d sets

end Pulse

end CutOverlaps.Lorentz
end

/-! Turn fixed-length detection into finite selectors on words. All bases and all target coordinate functionals are still arbitrary. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology
namespace Pulse
variable {Ω : Set E} {f : A → Lift E} {o x y z : E} {j n m b l : ℕ}

open Motion
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem sketch_norm (e : OrthonormalBasis ι ℝ E) (b v : E) :
    ‖sketch e b v‖ ≤ 2*‖b‖*‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  cases i with
  | none =>
    apply (inner_abs b v).trans
    linarith only [mul_nonneg (norm_nonneg b) (norm_nonneg v)]
  | some p =>
    rw [sketch,←chart_evaluation]
    exact (estimate_inner _ _ (e.norm_eq_one _)).trans ((spin_bound _ _ _).trans_eq
      (by rw [e.norm_eq_one,mul_one]))

def Offers (q : Core Ω f) (ι : Type*) [LinearOrder ι] [Fintype ι] (n : ℕ) (a : ℝ) :=
  ∀ P : Lift E, P.forward q.I → ∀ x ∈ q.I, ∀ (base : Word A n) {j : ℕ} (B : Word A j),
    ∀ y ∈ q.I, ∀ z ∈ q.I, ∀ (O : Rotor E) (e : OrthonormalBasis ι ℝ E)
      (L : (Motion.Axes ι → ℝ) →ₗ[ℝ] ℝ) (i : Motion.Axes ι),
    ∃ w t : Word A n, a * |L (axis i)| * (word f B).scale (some z) ≤
      |L (sketch e (O ((P * word f base).gradient x - (P * word f w).gradient x))
        (O ((word f (Fin.append B t)).value y - x)))|

variable [FiniteDimensional ℝ E] [Finite A] [Nonempty A]

theorem options (q : Core Ω f) (ho : o ∈ Ω)
    (span : hull (range (Core.point f o)) = ⊤)
    (moves : ¬ ∃ p : Option E, ∀ i, (f i).act p = p)
    (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] :
    ∃ (n : ℕ) (a : ℝ), 0 < a ∧ Offers q ι n a := by
  obtain ⟨N,t⟩ := q.interrogate (ι := ι) ho span moves
  obtain ⟨a,ha,r⟩ := t (2*N) (by omega) (dvd_mul_right ..)
  refine ⟨2*N,a,ha,?_⟩
  intro P hp x hx base j B y hy z hz O e L i
  obtain ⟨w,v,l,k,c⟩ := r P hp x hx (List.ofFn base) (List.ofFn B) y hy z hz O e L i
  obtain ⟨w,rfl⟩ := list_word w l
  obtain ⟨v,rfl⟩ := list_word v k
  refine ⟨w,v,?_⟩
  unfold word
  rw [lists]
  exact c

end Pulse

end CutOverlaps.Lorentz
end

/-! The position of every continuation is controlled by the local scale at a single fixed input. Tail closeness uses only the prescribed word, so endpoints need not be chosen from a coded dense subset. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology
namespace Pulse
variable {Ω : Set E} {f : A → Lift E} {o x y z : E} {j n m b l : ℕ}
open Motion Phase
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {a δ β : ℝ} {u D : ℕ}

def reach (q : Core Ω f) := q.c.distortion * q.c.M
def bound (q : Core Ω f) := 4 * q.c.stiff * reach q

theorem reach_pos (q : Core Ω f) : 0 < reach q := mul_pos q.c.distortion_pos q.c.radius

theorem bound_pos (q : Core Ω f) : 0 < bound q :=
  mul_pos (mul_pos (by norm_num) q.c.stiff_pos) (reach_pos q)

theorem spread (q : Core Ω f) (hz : z ∈ q.I) {B : Word A j}
    (hit : (word f B).scale (some z) ≤ β * period u)
    (P Q : Word A l) :
    ‖(word f (Fin.append B P)).value z - (word f (Fin.append B Q)).value z‖ ≤
      reach q * β * period u := by
  have p := at_word q P hz
  have r := at_word q Q hz
  rw [←dist_eq_norm,value_join q _ _ hz,value_join q _ _ hz]
  apply (scalar_width q B hz p r).trans
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hit q.c.distortion_pos.le)
    (q.c.length _ p _ r) dist_nonneg (mul_nonneg q.c.distortion_pos.le
      (((word f B).scale_pos _).le.trans hit))).trans_eq ?_
  unfold reach
  ring

theorem continuation (q : Core Ω f) (hz : z ∈ q.I) (hy : y ∈ q.I)
    {B : Word A j} (hit : (word f B).scale (some z) ≤ β * period u)
    (P : Word A l) (hb : j+l ≤ b)
    {w : Path A} (hw : w ∈ cylinder 0 B ∩ cylinder j P) :
    ‖(word f (block 0 b w)).value y - (word f (Fin.append B P)).value z‖ ≤
      q.c.distortion * (β * period u) * q.error l := by
  obtain ⟨t,eq⟩ := further f B P hb hw
  have h := at_word q t hy
  have k := at_word q P h
  rw [←dist_eq_norm,eq,mul_assoc,
    value_mul (G := word f P * word f t)
      ((word f P * word f t).regular (Lift.forward_mul _ (inside q P) (inside q t)) hy)
      (regular q B (value_in (Lift.forward_mul _ (inside q P) (inside q t)) hy)),
    value_mul (regular q t hy) (regular q P h),value_join q _ _ hz]
  exact (scalar_width q B hz k (at_word q P hz)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hit q.c.distortion_pos.le) (diameter q P h hz) dist_nonneg
    (mul_nonneg q.c.distortion_pos.le (((word f B).scale_pos _).le.trans hit)))
end Pulse

end CutOverlaps.Lorentz
end

/-! The frame of directly available infinitesimal perturbations on a crossing cylinder, realized by two continuation words with the same tail. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology
namespace Pulse
variable {Ω : Set E} {f : A → Lift E} {o x y z : E} {j n m b l : ℕ}
open Motion Phase
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {a δ β : ℝ} {u D : ℕ}

variable [FiniteDimensional ℝ E]

def arrow (e : OrthonormalBasis ι ℝ E) (F G : Lift E) (x y : E) :=
  sketch e (F.orth x (F.gradient x-G.gradient x)) (F.orth x (y-x))

theorem arrow_self (e : OrthonormalBasis ι ℝ E) (F G : Lift E) (x : E) :
    arrow e F G x x = 0 := by
  funext i
  cases i <;> simp [arrow,sketch]

def aim (f : A → Lift E) (B : Word A j) (v : Word A n) (t : Word A l) (z : E) :=
  (word f (Fin.append B (Fin.append v t))).value z

def rangeEdge (e : OrthonormalBasis ι ℝ E) (f : A → Lift E)
    (P : Lift E) (base : Word A n) (B : Word A j) (t : Word A l) (z : E)
    (i : Word A n × Word A n) :=
  arrow e (P * word f base) (P * word f i.1)
    (aim f B base t z) (aim f B i.2 t z)

theorem range_bound (q : Core Ω f) (hz : z ∈ q.I) (e : OrthonormalBasis ι ℝ E)
    (P : Lift E) (hP : P.forward q.U) (base : Word A n)
    (B : Word A j) (t : Word A l) (hit : (word f B).scale (some z) ≤ β * period u)
    (i : Word A n × Word A n) :
    ‖rangeEdge e f P base B t z i‖ ≤ bound q * β * period u := by
  let x := aim f B base t z
  have hx : x ∈ q.I := at_word q _ hz
  have gap := q.c.spin_gap _ _
    (P.forward_mul hP (insideU q base)) (P.forward_mul hP (insideU q i.1)) hx
  unfold rangeEdge arrow
  apply (sketch_norm _ _ _).trans
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left gap zero_le_two)
    (spread q hz hit (Fin.append i.2 t) (Fin.append base t))
    (norm_nonneg _) (by have := q.c.stiff_pos; positivity)).trans_eq ?_
  unfold bound
  ring

theorem range_low (q : Core Ω f) (hz : z ∈ q.I) (e : OrthonormalBasis ι ℝ E)
    (P : Lift E) (hP : P.forward q.I) (base : Word A n)
    (B : Word A j) (t : Word A l) (s : Offers q ι n a) (ha : 0 < a)
    (hit : δ ≤ (word f B).scale (some z))
    (L : (Motion.Axes ι → ℝ) →ₗ[ℝ] ℝ) (i : Motion.Axes ι) :
    ∃ r, a * δ * |L (axis i)| ≤ |L (rangeEdge e f P base B t z r)| := by
  let x := aim f B base t z
  have hx : x ∈ q.I := at_word q _ hz
  obtain ⟨w,v,low⟩ := s P hP x hx base B _ (at_word q t hz) z hz
    ((P*word f base).orth x) e L i
  have ev : (word f (Fin.append B v)).value ((word f t).value z) = aim f B v t z := by
    unfold aim
    rw [value_join q _ _ hz,value_join q _ _ hz,value_join q _ _ (at_word q t hz)]
  rw [ev] at low
  refine ⟨(w,v),le_trans ?_ low⟩
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left hit (by positivity)

end Pulse

end CutOverlaps.Lorentz
end

/-! Uniform choices for the chart radius, the length of the continuation, and the discarded endpoint levels. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology
namespace Pulse
variable {Ω : Set E} {f : A → Lift E} {o x y z : E} {j n m b l : ℕ}
open Motion Phase
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {a δ β : ℝ} {u D : ℕ}

variable {o₀ k N : ℕ} {γ r : ℝ}

def leakage (q : Core Ω f) (ι : Type*) [Fintype ι] :=
  Motion.factor ι + 2*q.c.speed*q.c.distortion + 2*q.c.speed*reach q +
    q.c.curvature*(reach q)^2

theorem leakage_pos (q : Core Ω f) (ι : Type*) [Fintype ι] :
    0 < leakage q ι := by
  have a := factor_pos ι
  have b := q.c.speed_pos
  have c := q.c.distortion_pos
  have d := reach_pos q
  have v := q.c.curvature_pos
  unfold leakage
  positivity

structure Focus (q : Core Ω f) (ι : Type*) [Fintype ι] (k : ℕ) (γ : ℝ) where
  r : ℝ
  o : ℕ
  pr : 0 < r
  po : 1 ≤ o
  tiny : period o ≤ r
  tail : ∀ i ≥ o, q.error i ≤ r
  precise : 2^k * leakage q ι * r ≤ γ/4

theorem focus (q : Core Ω f) (ι : Type*) [Fintype ι] (k : ℕ) (h : 0 < γ) :
    Nonempty (Focus q ι k γ) := by
  have a := leakage_pos q ι
  let r := γ/4/(2^k * leakage q ι)
  have p : 0 < r := by unfold r; positivity
  have net : Tendsto period atTop (𝓝 0) := by
    simp only [show period = fun i => (1/2:ℝ)^i from funext (fun _ => Components.tolerance_nat _)]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨d,hd⟩ := eventually_atTop.1
    ((eventually_ge_atTop 1).and ((net.eventually (gt_mem_nhds p)).and
      (q.small.eventually (gt_mem_nhds p))))
  exact ⟨⟨r,d,p,(hd d le_rfl).1,(hd d le_rfl).2.1.le,
    fun i hi => (hd i hi).2.2.le,(mul_div_cancel₀ _ (by positivity : 2^k*leakage q ι ≠ 0)).le⟩⟩

omit [LinearOrder ι] in
theorem Focus.errors (q : Core Ω f) (h : Focus q ι k γ)
    (lo : h.o ≤ u) (hi : u+h.o ≤ N) (long : h.o ≤ l)
    {a w : ℝ} (near : a ≤ h.r) (pos : 0 ≤ w) (wid : w ≤ reach q * period u) :
    2^(u+k) * (Motion.factor ι * period N + 2*q.c.speed*(q.c.distortion * period u * q.error l) +
      (a*(2*q.c.speed*w) + q.c.curvature * w^2)) ≤ γ/4 := by
  have p := period_pos u
  have t := h.pr
  have c := q.c.speed_pos
  have d := q.c.distortion_pos
  have v := q.c.curvature_pos
  have e := reach_pos q
  have pe : period N ≤ h.r * period u := by
    apply (thinner hi).trans
    rw [period,Nat.cast_add,Grid.tolerance_add,mul_comm]
    exact mul_le_mul_of_nonneg_right h.tiny p.le
  have err := mul_le_mul_of_nonneg_left pe (factor_pos ι).le
  have tail := mul_le_mul_of_nonneg_left (h.tail l long)
    (by positivity : 0 ≤ 2*q.c.speed*q.c.distortion*period u)
  have rot := mul_le_mul near (mul_le_mul_of_nonneg_left wid
    (by positivity : 0 ≤ 2*q.c.speed)) (by positivity) t.le
  have sqw := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos wid 2) v.le
  have cur := mul_le_mul_of_nonneg_left ((thinner lo).trans h.tiny)
    (by positivity : 0 ≤ q.c.curvature*(reach q)^2 * period u)
  have a1 : Motion.factor ι * period N + 2*q.c.speed*(q.c.distortion * period u * q.error l) +
      (a*(2*q.c.speed*w)+q.c.curvature*w^2) ≤ leakage q ι * h.r * period u := by
    unfold leakage
    linarith only [err,tail,rot,sqw,cur]
  refine (mul_le_mul_of_nonneg_left a1 (by positivity)).trans ?_
  rw [pow_add,mul_comm (2^u:ℝ),mul_mul_mul_comm,TestGeometry.cancel_period,mul_one,←mul_assoc]
  exact h.precise

end Pulse

end CutOverlaps.Lorentz
end

/-! A Lipschitz detector can be evaluated using the rounded group report. Its error includes both the variable continuation and the angular chart uncertainty. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology
namespace Pulse
variable {Ω : Set E} {f : A → Lift E} {o x y z : E} {j n m b l : ℕ}
open Motion Phase
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {a δ β : ℝ} {u D : ℕ}

variable [FiniteDimensional ℝ E] {γ : ℝ} {k N : ℕ}

theorem sampled (q : Core Ω f) (e : OrthonormalBasis ι ℝ E)
    (focus : Focus q ι k γ) (test : Detector (Motion.Axes ι) (u+k))
    (lo : focus.o ≤ u) (hi : u+focus.o ≤ N) (long : focus.o ≤ l)
    (R : Rotor E) (S : Motion E) (near : dist S.2 R ≤ focus.r)
    {F G : Lift E} (h : F.forward q.U) (g : G.forward q.U)
    (hx : x ∈ q.I) (hy : y ∈ q.I) (hz : z ∈ q.I)
    (width : ‖y-x‖ ≤ reach q * period u)
    (tail : ‖z-y‖ ≤ q.c.distortion * period u * q.error l)
    {Z : Motion E} (coarse : dist Z (S * F.offset G z) ≤ Motion.factor ι * period N) :
    |test.read (chart e R (Z * (F.offset G x)⁻¹)) -
      test.read (chart e R S + arrow e F G x y)| ≤ γ/4 := by
  apply (test.lip _ _).trans
  apply le_trans _ (Focus.errors q focus lo hi long near (norm_nonneg _) width)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have move : dist (Z * (F.offset G x)⁻¹) (S * F.nudge G x y) ≤
      Motion.factor ι * period N + 2*q.c.speed*(q.c.distortion * period u * q.error l) := by
    rw [Lift.nudge,←mul_assoc,Motion.right]
    apply (dist_triangle _ (S*F.offset G z) _).trans
    rw [Motion.left]
    exact add_le_add coarse ((q.c.offset_lipschitz F G h g hy hz).trans
      (mul_le_mul_of_nonneg_left tail (mul_nonneg zero_le_two q.c.speed_pos.le)))
  have r := (chart_lipschitz e R _ _).trans move
  have t := q.c.chart_taylor F G h g hx hy e R S
  rw [sub_sub] at t
  have a := norm_sub_le_norm_sub_add_norm_sub
    (chart e R (Z * (F.offset G x)⁻¹)) (chart e R (S * F.nudge G x y)) (chart e R S + arrow e F G x y)
  exact a.trans (add_le_add r t)

theorem at_continuation (q : Core Ω f) (hz : z ∈ q.I) (hy : y ∈ q.I)
    (e : OrthonormalBasis ι ℝ E) (focus : Focus q ι k γ)
    (test : Detector (Motion.Axes ι) (u+k))
    (lo : focus.o ≤ u) (hi : u+focus.o ≤ N) (long : focus.o ≤ l)
    (R : Rotor E) (S : Motion E) (near : dist S.2 R ≤ focus.r)
    {F G : Lift E} (h : F.forward q.U) (g : G.forward q.U)
    {B : Word A j} (hit : (word f B).scale (some z) ≤ period u)
    (base P : Word A l) (hb : j+l ≤ b)
    {w : Path A} (hw : w ∈ cylinder 0 B ∩ cylinder j P)
    {Z : Motion E} (coarse : dist Z (S * F.offset G ((word f (block 0 b w)).value y))
      ≤ Motion.factor ι * period N) :
    |test.read (chart e R (Z * (F.offset G ((word f (Fin.append B base)).value z))⁻¹)) -
      test.read (chart e R S + arrow e F G ((word f (Fin.append B base)).value z)
        ((word f (Fin.append B P)).value z))| ≤ γ/4 := by
  have h1 := spread q hz (β := 1) (u := u) (B := B) (by rwa [one_mul]) P base
  have h2 := continuation q hz hy (β := 1) (u := u) (B := B) (by rwa [one_mul]) P hb hw
  rw [mul_one] at h1
  rw [one_mul] at h2
  exact sampled q e focus test lo hi long R S near h g
    (at_word q _ hz) (at_word q _ hz) (at_word q _ hy) h1 h2 coarse

end Pulse

end CutOverlaps.Lorentz
end

/-! The test channel on an independent hidden string and a fresh word. It uses a single global record. Different basepoints change only the statistic evaluated from that record. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology
namespace Pulse
variable {Ω : Set E} {f : A → Lift E} {o x y z : E} {j n m b l : ℕ}
open Motion Phase
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {a δ β : ℝ} {u D : ℕ}
variable [FiniteDimensional ℝ E]
variable {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
variable {γ κ : ℝ} {k N : ℕ}

def applyOffset (F G : Lift E) (f : A → Lift E) (S : Y → Motion E) (y : E)
    (t : Y × Word A b) := S t.1 * F.offset G ((word f t.2).value y)

def transmit (e : OrthonormalBasis ι ℝ E) (F G : Lift E) (f : A → Lift E)
    (S : Y → Motion E) (y : E) (b N : ℕ) : Cells (Y × Word A b) :=
  record e N (applyOffset F G f S y)

def sample (b : ℕ) (t : Y × Path A) := (t.1,block 0 b t.2)

def channel (e : OrthonormalBasis ι ℝ E) (F G : Lift E) (f : A → Lift E)
    (S : Y → Motion E) (y : E) (b N : ℕ) : Cells (Y × Path A) :=
  (transmit e F G f S y b N).read
    (measurable_fst.prodMk ((measurable_block 0 b).comp measurable_snd))

def decoded (e : OrthonormalBasis ι ℝ E) (F G : Lift E) (f : A → Lift E)
    (S : Y → Motion E) (y : E) (b N : ℕ) (t : Y × Path A) :=
  applyOffset F G f S y (sample b (pick (channel e F G f S y b N) t))

omit [Nonempty A] [LinearOrder ι] in
theorem readable (e : OrthonormalBasis ι ℝ E) (F G : Lift E) (f : A → Lift E)
    (S : Y → Motion E) (y : E) (b N : ℕ) (g : Motion E → ℝ) :
    (channel e F G f S y b N).Known (fun t => g (decoded e F G f S y b N t)) := by
  intro s t h
  dsimp only [decoded]
  rw [same_pick _ h]

omit [Nonempty A] [LinearOrder ι] in
theorem decode_ok (e : OrthonormalBasis ι ℝ E) (F G : Lift E) (f : A → Lift E)
    (S : Y → Motion E) (y : E) (b N : ℕ) (t : Y × Path A) :
    dist (decoded e F G f S y b N t)
      (S t.1 * F.offset G ((word f (block 0 b t.2)).value y)) ≤ Motion.factor ι * period N := by
  rw [dist_comm]
  exact record_close e (g := applyOffset F G f S y (b := b))
    (x := sample b t) (y := sample b (pick (channel e F G f S y b N) t))
    (picked (channel e F G f S y b N) t)

end Pulse

end CutOverlaps.Lorentz
end
