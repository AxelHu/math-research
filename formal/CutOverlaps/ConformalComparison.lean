import CutOverlaps.ConformalConditional

/-! Exact cancellation of the common right-hand derivative. The resulting observation agrees with the finite channel up to three units of resolution, uniformly over all strings. -/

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

open Components MeasureTheory
variable {q : Core Ω f} [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem cancel_motion (X Y Z : Motion E) : X*Y * (Z*Y)⁻¹ = X * Z⁻¹ := by
  rw [_root_.mul_inv_rev,mul_assoc,mul_inv_cancel_left]

theorem divide (q : Core Ω f) (hx : x ∈ q.I)
    (P R : Word A b) (a i : Word A n) (t : Inner A b m) :
    field f x (extra P R a t) * (field f x (plain P R i t))⁻¹ =
      field f ((word f (plain P R a t)).value x) t.1.1 *
      (word f (Fin.append P a)).offset (word f (Fin.append P i))
        ((word f (shared R t.1.2 t.2)).value x) := by
  let Y := shared R t.1.2 t.2
  have r (u : Word A n) :
      (word f (plain P R u t)).motion x =
        (word f (Fin.append P u)).motion ((word f Y).value x) * (word f Y).motion x :=
    motion_join q _ _ hx
  unfold field extra
  rw [motion_join q _ _ hx,r a,r i,mul_assoc,cancel_motion]
  rfl

omit [FiniteDimensional ℝ E] in
theorem first_close (q : Core Ω f) (hx : x ∈ q.I)
    (P R : Word A b) (a : Word A n) (t : Inner A b m) :
    dist ((word f (plain P R a t)).value x) ((word f P).value x) ≤ q.error b := by
  let Y := shared R t.1.2 t.2
  have s := at_word q Y hx
  rw [plain_eq,value_mul (regular q Y hx) (regular q _ s),value_join q _ _ s]
  exact diameter q _ (at_word q a s) hx

theorem signal_close (d : Sharp q b N) (hx : x ∈ q.I)
    (P R : Word A b) (a i : Word A n) (t : Inner A b m) :
    dist (field f x (extra P R a t) * (field f x (plain P R i t))⁻¹)
      (applyOffset (word f P * word f a) (word f P * word f i) f
        (field f ((word f P).value x)) ((word f R).value x) t.1) ≤ 3 * period N := by
  rw [divide q hx,applyOffset,←joined,←joined]
  refine (composition ..).trans ?_
  have h := d.shift t.1.1 (at_word q _ hx) (at_word q _ hx) (first_close q hx P R a t)
  have r := q.c.offset_lipschitz _ _ (insideU q (Fin.append P a)) (insideU q (Fin.append P i))
    (at_word q t.1.2 (at_word q R hx)) (at_word q (shared R t.1.2 t.2) hx)
  rw [←dist_eq_norm] at r
  have near : dist ((word f (shared R t.1.2 t.2)).value x)
      ((word f t.1.2).value ((word f R).value x)) ≤ q.error b := by
    rw [shared,value_join q _ _ hx]
    exact diameter q _ (at_word q _ hx) (at_word q _ hx)
  rw [show (3:ℝ)*period N = period N + 2*period N by ring]
  refine add_le_add h (r.trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left near q.c.speed_pos.le).trans
    d.small) zero_le_two

end Pulse

end CutOverlaps.Lorentz
end

/-! A linear spelling horizon gives a uniform logarithmic height bound for the derivative record, including all input points in the compact core. -/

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

open Components MeasureTheory
variable {q : Core Ω f} [FiniteDimensional ℝ E]

variable [Finite A] [Nonempty A]

theorem height_limit (q : Core Ω f) (C : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ N : ℕ, 0 < N → ∀ {m : ℕ}, m ≤ C*N →
      ∀ y ∈ q.I, ∀ u : Word A m, |(field f y u).1.toAdd| ≤ ((M*N:ℕ):ℝ) := by
  obtain ⟨b,hb,u,lo⟩ := q.lower
  let v := -Real.log b
  have pv : 0 ≤ v := neg_nonneg.mpr (Real.log_nonpos hb.le u.le)
  obtain ⟨M,large⟩ := exists_nat_gt (max ((C:ℝ)*v) (Real.log q.c.constant))
  obtain ⟨first,last⟩ := max_lt_iff.mp large
  have pm : (0:ℝ) < M := (mul_nonneg (Nat.cast_nonneg _) pv).trans_lt first
  refine ⟨M,by exact_mod_cast pm,?_⟩
  intro N pn m h y hy t
  change |Real.log ((word f t).scale (some y))| ≤ _
  rw [Nat.cast_mul,abs_le]
  have lower := Real.log_le_log (pow_pos hb _) (lo (List.ofFn t) y hy)
  rw [List.length_ofFn,Real.log_pow] at lower
  have upper := q.decay (List.ofFn t) hy
  have cheap := (mul_le_of_le_one_right q.c.constant_pos.le
    (show q.c.ratio ^ (List.ofFn t).length ≤ 1 from pow_le_one₀ q.c.ratio_pos.le q.c.ratio_lt.le))
  have top := Real.log_le_log ((word f t).scale_pos (some y)) (upper.trans cheap)
  constructor
  · have mh : (m:ℝ) ≤ (C:ℝ)*N := by exact_mod_cast h
    have l : (m:ℝ)*v ≤ M*(N:ℝ) := (mul_le_mul_of_nonneg_right mh pv).trans
      (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right first.le (Nat.cast_nonneg _))
    unfold v at l
    unfold word
    linarith only [l,lower]
  exact top.trans (last.le.trans (le_mul_of_one_le_right pm.le
    (by exact_mod_cast (show 1 ≤ N from pn))))

end Pulse

end CutOverlaps.Lorentz
end

/-! Decoding the terminal derivative from either output costs a single uniform precision allowance, even for arbitrary dependence in the preceding spelling. -/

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

open Components MeasureTheory
variable {q : Core Ω f} [FiniteDimensional ℝ E]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]

def sight (e : OrthonormalBasis ι ℝ E) (f : A → Lift E) (x : E)
    (N : ℕ) (w : X → Word A n) : Cells X := record e N (fun t => field f x (w t))

def EndsIn (f : A → Lift E) (w : X × Word A m → Word A n) :=
  ∀ t : X, ∃ (l : ℕ) (P : Word A l), ∀ u, word f (w (t,u)) = word f P * word f u

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [FiniteDimensional ℝ E] in
theorem plain_ends (f : A → Lift E) (P R : Word A b) (a : Word A n) :
    EndsIn (m := m) f (plain P R a) :=
  fun t => ⟨_,Fin.append (Fin.append P a) (Fin.append t.2 R),fun u => last_eq f P R a (t,u)⟩

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [FiniteDimensional ℝ E] in
theorem extra_ends (f : A → Lift E) (P R : Word A b) (a : Word A n) :
    EndsIn (m := m) f (extra P R a) :=
  fun t => ⟨_,Fin.append t.1 (Fin.append (Fin.append P a) (Fin.append t.2 R)),
    fun u => last_eq_extra f P R a (t,u)⟩

omit [LinearOrder ι] in
theorem read_right (e : OrthonormalBasis ι ℝ E) (d : Sharp q b N) (h : b ≤ m) (hx : x ∈ q.I)
    (μ : Measure (X × Word A m)) [IsProbabilityMeasure μ] {w : X × Word A m → Word A n}
    (ends : EndsIn f w) :
    cost μ ((record e N (field f x)).read measurable_snd)
      ((divulge X (caps A b m)).pair (sight e f x N w)) ≤ penalty ι := by
  refine resolve e μ (g := fun z => field f x z.2) ?_
  rintro ⟨t,u⟩ ⟨t',v⟩ same
  have eq : t' = t := same.1.1
  subst t'
  obtain ⟨l,P,p⟩ := ends t
  have r (U : Word A m) : field f x (w (t,U)) =
      (word f P).motion ((word f U).value x) * field f x U := by
    unfold field
    rw [p,Lift.product_motion _ _ (regular q _ hx) (regular q _ (at_word q _ hx))]
  have close : dist (field f x (w (t,u))) (field f x (w (t,v))) ≤
      Motion.factor ι * period N :=
    record_close e (g := fun z => field f x (w z)) same.2
  rw [r,r] at close
  have near := d.shift P (at_word q u hx) (at_word q v hx) (caps_close q h same.1.2 hx hx)
  apply magnify
  change dist (field f x u) (field f x v) ≤ _
  rw [←Motion.left _ _ ((word f P).motion ((word f u).value x))]
  refine (dist_triangle _ ((word f P).motion ((word f v).value x) * field f x v) _).trans ?_
  rw [Motion.right]
  rw [dist_comm] at near
  linarith only [near,close,period_pos N]

end Pulse

end CutOverlaps.Lorentz
end

/-! Once both derivative observations are rounded, their quotient still discloses the finite perturbation channel up to bounded entropy. -/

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

open Components MeasureTheory
variable {q : Core Ω f} [FiniteDimensional ℝ E]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]

def sharedSignal (e : OrthonormalBasis ι ℝ E) (f : A → Lift E) (x : E)
    (N : ℕ) (P R : Word A b) (a i : Word A n) : Cells (Word A m × Word A b) :=
  reception e (word f P) f (field f ((word f P).value x)) ((word f R).value x) a b N i

omit [LinearOrder ι] in
theorem read_ratio (e : OrthonormalBasis ι ℝ E) (d : Sharp q b N) (hx : x ∈ q.I)
    (P R : Word A b) (a i : Word A n)
    (μ : Measure (Inner A b m)) [IsProbabilityMeasure μ] (H : Cells (Inner A b m)) :
    cost μ ((sharedSignal e f x N P R a i).read measurable_fst)
      (H.pair ((sight e f x N (extra P R a)).pair (sight e f x N (plain P R i)))) ≤ penalty ι := by
  let g := fun t : Inner A b m => applyOffset (word f P * word f a) (word f P * word f i)
    f (field f ((word f P).value x)) ((word f R).value x) t.1
  let u := fun t : Inner A b m => field f x (extra P R a t)
  let v := fun t : Inner A b m => field f x (plain P R i t)
  have near (t : Inner A b m) : dist (u t * (v t)⁻¹) (g t) ≤ 3 * period N :=
    signal_close d hx P R a i t
  refine resolve e μ (g := g) ?_
  intro t w same
  have l := record_close e (g := u) same.2.1
  have r := record_close e (g := v) same.2.2
  have middle := composition (u t) ((v t)⁻¹) (u w) ((v w)⁻¹)
  rw [Motion.inverse] at middle
  refine (dist_triangle4 _ (u t * (v t)⁻¹) (u w * (v w)⁻¹) _).trans ?_
  rw [dist_comm (g t)]
  linarith only [near t,near w,middle,l,r]

end Pulse

end CutOverlaps.Lorentz
end

/-! The word entropy charge for each selector. Each observation alone retains the entropy of the terminal random block, and together they additionally retain the entropy of the quotient. -/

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

open Components MeasureTheory
variable {q : Core Ω f} [FiniteDimensional ℝ E]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]

open scoped GroupGain
variable {p : Process A} {e : OrthonormalBasis ι ℝ E}
variable {μ : Measure (Word A m)} [IsProbabilityMeasure μ]

def innerLaw (p : Process A) (b : ℕ) (μ : Measure (Word A m)) :=
  (μ.prod (Angles.marginal p b)).prod μ

instance inner_prob (p : Process A) (b : ℕ) (μ : Measure (Word A m)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (innerLaw p b μ) := by unfold innerLaw; infer_instance

def visible (A : Type*) [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (b m : ℕ) : Cells (Inner A b m) :=
  both ((caps A b m).read measurable_fst) (caps A b m)

def bill (e : OrthonormalBasis ι ℝ E) (f : A → Lift E) (x : E) (N : ℕ) (p : Process A)
    (μ : Measure (Word A m)) (w : Inner A b m → Word A n) :=
  cost (innerLaw p b μ) (sight e f x N w) (visible A b m)

omit [LinearOrder ι] in
theorem floor_bill (e : OrthonormalBasis ι ℝ E) (d : Sharp q b N) (h : b ≤ m)
    (hx : x ∈ q.I) (p : Process A) (μ : Measure (Word A m)) [IsProbabilityMeasure μ]
    {w : Inner A b m → Word A n} (ends : EndsIn f w) :
    grade e f x b N μ ≤ bill e f x N p μ w + penalty ι :=
  retain (μ.prod (Angles.marginal p b)) μ ((caps A b m).read measurable_fst) (caps A b m)
    (record e N (field f x)) (sight e f x N w)
    (read_right e d h hx _ ends)

omit [LinearOrder ι] in
theorem shared_bill (e : OrthonormalBasis ι ℝ E) (d : Sharp q b N) (h : b ≤ m)
    (hx : x ∈ q.I) (p : Process A) (μ : Measure (Word A m)) [IsProbabilityMeasure μ]
    (P R : Word A b) (a i : Word A n) :
    cost (μ.prod (Angles.marginal p b)) (sharedSignal e f x N P R a i)
      ((caps A b m).read measurable_fst) + grade e f x b N μ ≤
    bill e f x N p μ (extra P R a) + bill e f x N p μ (plain P R i) +
      (penalty ι + penalty ι) :=
  retention (μ.prod (Angles.marginal p b)) μ ((caps A b m).read measurable_fst)
    (sharedSignal e f x N P R a i) (caps A b m) (record e N (field f x))
    (sight e f x N (extra P R a)) (sight e f x N (plain P R i))
    (read_ratio e d hx P R a i _ _) (read_right e d h hx _ (plain_ends f P R i))

end Pulse

end CutOverlaps.Lorentz
end

/-! Sampling the selector from the original process. A fixed finite word has a strictly positive mass, so every individual excess is paid for by the average excess. -/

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

open Components MeasureTheory
variable {q : Core Ω f} [FiniteDimensional ℝ E]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]

open scoped GroupGain
variable {p : Process A} {e : OrthonormalBasis ι ℝ E}
variable {μ : Measure (Word A m)} [IsProbabilityMeasure μ]

theorem atom_low (p : Process A) (hp : p.Positive) [Nonempty A] (n : ℕ) :
    ∃ w : ℝ, 0 < w ∧ ∀ i : Word A n, w ≤ (Angles.marginal p n).real {i} := by
  let F := fun i : Word A n => (Angles.marginal p n).real {i}
  obtain ⟨i,_,h⟩ := Finset.exists_min_image Finset.univ F Finset.univ_nonempty
  refine ⟨F i,?_,fun j => h j (Finset.mem_univ _)⟩
  unfold F
  rw [measureReal_def,Angles.marginal,Measure.map_apply (measurable_block _ _)
    (measurableSet_singleton _)]
  exact p.cylinder_pos hp i

variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (π : Measure I) [IsProbabilityMeasure π] {w : ℝ}

theorem paid_atom (pw : 0 < w) (live : ∀ i, w ≤ π.real {i}) (g : I → ℝ) (h K : ℝ)
    (floor : ∀ i, h ≤ g i + K) (i : I) :
    g i - h + K ≤ ((∫ i, g i ∂π)-h+K)/w := by
  let a := fun i => g i - h + K
  have nn (i : I) : 0 ≤ a i := by unfold a; linarith only [floor i]
  have avg : ∫ i, a i ∂π = (∫ i, g i ∂π)-h+K := by
    unfold a
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite]
    simp
  rw [le_div_iff₀ pw,mul_comm,←avg,integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (live i) (nn i)).trans
    (Finset.single_le_sum (fun j _ => mul_nonneg measureReal_nonneg (nn j)) (Finset.mem_univ i))

def netOffset (J L U K w : ℝ) (c : ℕ) := J+K + L*c*(2*K/w + K+U)

def netSlope (L w : ℝ) (c : ℕ) := L*c/w

theorem paid_mean (pw : 0 < w) (live : ∀ i, w ≤ π.real {i})
    (x y : I → ℝ) (a : I) (h K z J L U : ℝ) (pl : 0 ≤ L)
    (hx : ∀ i, h ≤ x i + K) (hy : ∀ i, h ≤ y i + K)
    (lower : z ≤ h + (J+K) + L * ∑ i, (x a - h + K + (y i - h + K) + (K + U))) :
    z ≤ h + netOffset J L U K w (Fintype.card I) + netSlope L w (Fintype.card I) *
      (((∫ i, x i ∂π) + ∫ i, y i ∂π) - 2*h) := by
  let c := ((∫ i, x i ∂π)-h+K)/w + ((∫ i, y i ∂π)-h+K)/w + (K + U)
  have ub : z ≤ h+(J+K) + L * ∑ _i : I, c :=
    lower.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      add_le_add (add_le_add (paid_atom π pw live x h K hx a)
        (paid_atom π pw live y h K hy i)) le_rfl) pl))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ub
  apply ub.trans_eq
  unfold c netOffset netSlope
  ring

end Pulse

end CutOverlaps.Lorentz
end

/-! One application of the channel bound, with the first and third fresh blocks fixed. The selector is averaged under its ordinary positive marginal. -/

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

open Components MeasureTheory
variable {q : Core Ω f} [FiniteDimensional ℝ E]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]

open scoped GroupGain
variable {p : Process A} {e : OrthonormalBasis ι ℝ E}
variable {μ : Measure (Word A m)} [IsProbabilityMeasure μ]

variable {ρ J L U w : ℝ} [Nonempty A]

def offsetCost (ι : Type*) [Fintype ι] (A : Type*) [Fintype A]
    (n : ℕ) (J L U w : ℝ) := netOffset J L U (penalty ι) w (Fintype.card (Word A n))

def slopeCost (A : Type*) [Fintype A] (n : ℕ) (L w : ℝ) :=
  netSlope L w (Fintype.card (Word A n))

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem slope_nn (A : Type*) [Fintype A] (n : ℕ) (pl : 0 ≤ L) (pw : 0 < w) :
    0 ≤ slopeCost A n L w := by
  unfold slopeCost netSlope
  positivity

omit [LinearOrder ι] in
theorem Excess.row (c : Excess (Y := Word A m) q e p ρ J L U n b N) (pl : 0 ≤ L)
    (d : Sharp q b N) (h : b ≤ m) (hx : x ∈ q.I) (μ : Measure (Word A m)) [IsProbabilityMeasure μ]
    (P R : Word A b) (pw : 0 < w) (live : ∀ i, w ≤ (Angles.marginal p n).real {i}) :
    ρ*N ≤ grade e f x b N μ + offsetCost ι A n J L U w + slopeCost A n L w *
      (((∫ i, bill e f x N p μ (extra P R i) ∂Angles.marginal p n) +
         (∫ i, bill e f x N p μ (plain P R i) ∂Angles.marginal p n)) -
        2*grade e f x b N μ) := by
  let a : Word A n := Classical.arbitrary _
  refine paid_mean _ pw live (fun i => bill e f x N p μ (extra P R i))
    (fun i => bill e f x N p μ (plain P R i)) a _ (penalty ι) _ J L U pl
    (fun i => floor_bill e d h hx p μ (extra_ends f P R i))
    (fun i => floor_bill e d h hx p μ (plain_ends f P R i)) ?_
  let y := (word f P).value x
  have hy : y ∈ q.I := at_word q P hx
  have crossing := c μ (field f y) (caps A b m) (word f P) (inside q P) (insideU q P)
    _ (at_word q R hx) a
  have up := grade_move e μ d h hy hx
  have low := grade_move e μ d h hx hy
  refine crossing.trans (add_le_add ?_
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) pl))
  · change grade e f y b N μ + J ≤ _
    linarith only [up]
  change cost _ (sharedSignal e f x N P R a i) _ - grade e f y b N μ + U ≤ _
  linarith only [low,shared_bill e d h hx p μ P R a i]

end Pulse

end CutOverlaps.Lorentz
end

/-! Average over both independent buffers. The words that now occur are ordinary unconditioned concatenations of independent blocks. -/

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

open Components MeasureTheory
variable {q : Core Ω f} [FiniteDimensional ℝ E]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]

open scoped GroupGain
variable {p : Process A} {e : OrthonormalBasis ι ℝ E}
variable {μ : Measure (Word A m)} [IsProbabilityMeasure μ]

variable {ρ J L U w : ℝ} [Nonempty A]

def outskirts (p : Process A) (b n : ℕ) :=
  ((Angles.marginal p b).prod (Angles.marginal p b)).prod (Angles.marginal p n)

instance outskirts_prob (p : Process A) (b n : ℕ) : IsProbabilityMeasure (outskirts p b n) := by
  unfold outskirts
  infer_instance

def forward (t : Outer A b n) := extra (m := m) t.1.1 t.1.2 t.2
def other (t : Outer A b n) := plain (m := m) t.1.1 t.1.2 t.2

theorem average_rows {X I : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite X] [MeasurableSpace I] [MeasurableSingletonClass I] [Finite I]
    (π : Measure X) [IsProbabilityMeasure π] (ν : Measure I) [IsProbabilityMeasure ν]
    (x y : X × I → ℝ) {z h J L : ℝ}
    (le : ∀ t, z ≤ h+J + L * (((∫ i, x (t,i) ∂ν)+(∫ i, y (t,i) ∂ν))-2*h)) :
    z ≤ h+J + L * (((∫ t, x t ∂π.prod ν)+(∫ t, y t ∂π.prod ν))-2*h) := by
  have p := integral_mono (μ := π) (f := fun _ => z) Integrable.of_finite
    Integrable.of_finite le
  rw [integral_const,integral_add Integrable.of_finite Integrable.of_finite,
    integral_const,integral_const_mul,integral_sub Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,integral_const] at p
  rw [integral_prod x Integrable.of_finite,integral_prod y Integrable.of_finite]
  simpa only [probReal_univ,one_smul] using p

omit [LinearOrder ι] in
theorem Excess.total (c : Excess (Y := Word A m) q e p ρ J L U n b N) (pl : 0 ≤ L)
    (d : Sharp q b N) (h : b ≤ m) (hx : x ∈ q.I) (μ : Measure (Word A m)) [IsProbabilityMeasure μ]
    (pw : 0 < w) (live : ∀ i, w ≤ (Angles.marginal p n).real {i}) :
    ρ*N ≤ grade e f x b N μ + offsetCost ι A n J L U w + slopeCost A n L w *
      (((∫ t, bill e f x N p μ (forward t) ∂outskirts p b n) +
         (∫ t, bill e f x N p μ (other t) ∂outskirts p b n)) -
        2*grade e f x b N μ) :=
  average_rows ((Angles.marginal p b).prod (Angles.marginal p b)) (Angles.marginal p n)
    (fun t => bill e f x N p μ (forward t)) (fun t => bill e f x N p μ (other t))
    (fun t => c.row pl d h hx μ t.1 t.2 pw live)

end Pulse

end CutOverlaps.Lorentz
end

/-! A finite permutation identifies the conditional experiment with independent blocks in spelling order. There is no assumption about independence within any block. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts
open Step
namespace Pulse
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
variable {p : Process A} {k l n m b : ℕ}
open scoped GroupGain

variable {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]
variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]

abbrev Parts (A : Type*) (b n m : ℕ) :=
  (Word A b × Word A n) × (Word A b × (Word A b × Word A m))

def arrange : (Outer A b n × Inner A b m) ≃ (Word A m × Parts A b n m) where
  toFun z := (z.2.1.1,((z.1.1.1,z.1.2),(z.2.1.2,(z.1.1.2,z.2.2))))
  invFun z := (((z.2.1.1,z.2.2.2.1),z.2.1.2),((z.1,z.2.2.1),z.2.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def dress (p : Process A) (b n : ℕ) (μ : Measure (Word A m)) :=
  ((Angles.marginal p b).prod (Angles.marginal p n)).prod
    ((Angles.marginal p b).prod ((Angles.marginal p b).prod μ))

instance dress_prob (p : Process A) (b n : ℕ) (μ : Measure (Word A m)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (dress p b n μ) := by unfold dress; infer_instance

def trial (p : Process A) (b n : ℕ) (μ : Measure (Word A m)) :=
  (outskirts p b n).prod (innerLaw p b μ)

instance trial_prob (p : Process A) (b n : ℕ) (μ : Measure (Word A m)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (trial p b n μ) := by unfold trial; infer_instance

omit [MeasurableSingletonClass Y] [MeasurableSingletonClass X] [Finite Y] [Finite X] in
theorem single_prod {μ : Measure X} {ν : Measure Y} [SFinite ν] {x : X} {y : Y} :
    (μ.prod ν) {(x,y)} = μ {x} * ν {y} := by
  rw [←singleton_prod_singleton,Measure.prod_prod]

theorem permute (p : Process A) (b n : ℕ) (μ : Measure (Word A m)) [IsProbabilityMeasure μ] :
    MeasurePreserving arrange (trial p b n μ) (μ.prod (dress p b n μ)) := by
  refine ⟨measurable_of_finite _,Measure.ext_of_singleton ?_⟩
  rintro ⟨s,⟨p₀,i⟩,u,r,v⟩
  have pre : arrange ⁻¹' {(s,(p₀,i),u,r,v)} = {(((p₀,r),i),((s,u),v))} := by
    ext t
    change arrange t = arrange (((p₀,r),i),((s,u),v)) ↔ t = (((p₀,r),i),((s,u),v))
    exact arrange.injective.eq_iff
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _),pre]
  change trial p b n μ {(((p₀,r),i),((s,u),v))} = _
  simp only [trial,dress,outskirts,innerLaw,single_prod]
  ac_rfl

end Pulse

end CutOverlaps.Lorentz
end
