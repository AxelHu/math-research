import CutOverlaps.ConformalDerivative
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Finite-scale flag cost with a logarithmic, coefficient-independent remainder. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.Lorentz
open Motion Pulse

namespace Pulse
open Components Angles

/-- Polynomially many extra cells cost only logarithmically many bits. -/
theorem count_allowance (C M q n : ℕ) (pos : 0 < n) :
    let R := C*M^q+q
    ((C*(M*n)^q*2^(q*n) : ℕ):ℝ) *
      tolerance ((q:ℝ)*n + R*Real.logb 2 (n+1)) ≤ 1 := by
  let R := C*M^q+q
  have h : C*(M*n)^q ≤ (n+1)^R := by
    rw [show R = C*M^q+q from rfl,pow_add,mul_pow,← mul_assoc]
    exact Nat.mul_le_mul ((C*M^q).lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _))
      (Nat.pow_le_pow_left (Nat.le_succ _) _)
  dsimp only
  rw [tolerance, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),←div_eq_mul_inv,
    div_le_one (by positivity),Real.rpow_add (by norm_num : (0:ℝ) < 2),
    ←Nat.cast_mul,Real.rpow_natCast,mul_comm ((C*M^q+q:ℕ):ℝ),
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≠ 1) (by positivity),
    mul_comm ((2:ℝ)^(q*n))]
  exact_mod_cast Nat.mul_le_mul_right (2^(q*n)) h

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem flag_bound (P Y : Cells X) {q n R : ℕ} {α ε : ℝ} (pos : 0 < n) (pa : 0 < α)
    (count : P.parts.card * tolerance ((q:ℝ)*n + R*Real.logb 2 (n+1)) ≤ 1)
    (rich : ((q:ℝ)-ε)*n ≤ Cells.entropy μ univ P Y) :
    μ.real (heavy μ P Y (((q:ℝ)-α)*n)) ≤
      ε/α + ((R:ℝ)+1)*Real.logb 2 (n+1)/(α*n) := by
  have h : 1 ≤ Real.logb 2 (n+1) := by
    apply (Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)).symm.le.trans
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      (by have : (1:ℝ) ≤ n := by exact_mod_cast pos
          linarith)
  let w := μ.real (heavy μ P Y (((q:ℝ)-α)*n))
  have low := rich.trans (Angles.flag_cost μ P Y (((q:ℝ)-α)*n) count)
  have nn : 0 ≤ w*(R*Real.logb 2 (n+1)) :=
    mul_nonneg measureReal_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have pn : 0 < (n:ℝ) := by exact_mod_cast pos
  change w ≤ _
  rw [← sub_le_iff_le_add',le_div_iff₀ (mul_pos pa pn),sub_mul,←mul_assoc (ε/α),
    div_mul_cancel₀ _ pa.ne']
  dsimp only [w] at nn ⊢
  linarith only [h,nn,low]

end Pulse

end CutOverlaps.Lorentz
end

/-! The number of logarithmic similarity coordinates agrees with the real dimension of ℝ × O(d). -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.Lorentz
open Motion Pulse

namespace Pulse

theorem rank_formula (ι : Type*) [Fintype ι] [LinearOrder ι] :
    rank ι = 1 + Fintype.card ι * (Fintype.card ι - 1) / 2 := by
  let L := {p : ι × ι // p.1 < p.2}
  let R := {p : ι × ι // ¬p.1 = p.2}
  let split : L ⊕ L ≃ R :=
    { toFun := Sum.elim (fun p => ⟨p.val,p.property.ne⟩)
        (fun p => ⟨p.val.swap,p.property.ne'⟩)
      invFun := fun p => if h : p.val.1 < p.val.2 then Sum.inl ⟨p.val,h⟩
        else Sum.inr ⟨p.val.swap,lt_of_le_of_ne (le_of_not_gt h) (Ne.symm p.property)⟩
      left_inv := by
        rintro (p|p)
        · simp only [Sum.elim_inl, dif_pos p.property]
          rfl
        · simp only [Sum.elim_inr,Prod.fst_swap,Prod.snd_swap,
            dif_neg (not_lt_of_ge p.property.le),Prod.swap_swap]
          rfl
      right_inv := by
        intro p
        dsimp only
        split <;> rfl }
  let diag : {p : ι × ι // p.1 = p.2} ≃ ι :=
    { toFun := fun p => p.val.1
      invFun := fun i => ⟨(i,i),rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl p.property)
      right_inv := fun _ => rfl }
  have eq := Fintype.card_congr split
  dsimp only [R,L] at eq
  rw [Fintype.card_sum,Fintype.card_subtype_compl,Fintype.card_prod,
    Fintype.card_congr diag,← Nat.mul_sub_one] at eq
  unfold rank Motion.Axes
  rw [Fintype.card_option]
  omega

end Pulse

end CutOverlaps.Lorentz
end

/-! List counting on one spelling atom. Null atoms and unrealized output cells are allowed. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.Lorentz
open Motion Pulse

namespace Pulse
open Components Angles

variable {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ : Measure X} [IsProbabilityMeasure μ] {P Y : Cells X} {t c : ℝ} {E : Set X}

/-- After removal of the heavy cells, no renormalization takes place. -/
theorem local_bound (h : Listed P Y E t c) (x : X) :
    μ.real ((E \ heavy μ P Y t) ∩ Y.atPoint x) ≤ c * μ.real (Y.atPoint x) := by
  let U := Y.atPoint x
  let A := (E \ heavy μ P Y t) ∩ U
  obtain ⟨s,cost,listed⟩ := h x
  have row (V : Set X) (hV : V ∈ P.parts) :
      μ.real (A ∩ V) ≤ if V ∈ s then tolerance t * μ.real U else 0 := by
    rcases (A ∩ V).eq_empty_or_nonempty with zero|⟨y,⟨⟨hy,light⟩,inU⟩,inV⟩
    · rw [zero,measureReal_empty]
      split
      · exact mul_nonneg (tolerance_pos _).le measureReal_nonneg
      exact le_rfl
    have found := listed y inU hy
    have price : μ.real (Y.atPoint y ∩ P.atPoint y) ≤ tolerance t * μ.real (Y.atPoint y) :=
      not_lt.mp light
    rw [Y.stable inU,P.eq_of_mem hV inV] at price
    rw [P.eq_of_mem hV inV] at found
    rw [if_pos found]
    exact (measureReal_mono (show A ∩ V ⊆ U ∩ V from fun _ hz => ⟨hz.1.2,hz.2⟩)).trans price
  change μ.real A ≤ _
  rw [←P.mass_sum μ (Set.toFinite A).measurableSet]
  refine (Finset.sum_le_sum row).trans ?_
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,←mul_assoc]
  have count : (P.parts.filter (fun V => V ∈ s)).card ≤ s.card :=
    Finset.card_le_card fun _ hz => (Finset.mem_filter.mp hz).2
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) (tolerance_pos _).le).trans cost)
    measureReal_nonneg

end Pulse

end CutOverlaps.Lorentz
end

/-! Vector cells read the inverse orthogonal action. Directions may depend on the word inside a fixed spelling atom. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.Lorentz
open Motion Pulse

namespace Pulse
open Components Angles Phase
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {X : Type*} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def vectorCell (e : OrthonormalBasis ι ℝ E) (n : ℕ) (g : X → Motion E) (z : X → E)
    (h : ℤ) (w : ι → ℤ) : Set X :=
  {x | digit n 0 (g x).1.toAdd = h ∧
    ∀ i, digit n 0 ⟪(g x).2.symm (z x),e i⟫ = w i}

variable {e : OrthonormalBasis ι ℝ E} {n R : ℕ} {g : X → Motion E} {z : X → E}
    {h : ℤ} {w : ι → ℤ}

omit [FiniteDimensional ℝ E] in
theorem vector_close {u v : X} (a : u ∈ vectorCell e n g z h w)
    (b : v ∈ vectorCell e n g z h w) :
    dist ((g u).2.symm (z u)) ((g v).2.symm (z v)) ≤ Fintype.card ι * period n := by
  rw [dist_eq_norm]
  apply Motion.vector_bound e
  intro i
  rw [inner_sub_left]
  exact Phase.close ((a.2 i).trans (b.2 i).symm)

variable [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X] {Y : Cells X}

omit [FiniteDimensional ℝ E] [Finite X] [MeasurableSingletonClass X] in
theorem vector_drift (near : ∀ x, ∀ u ∈ Y.atPoint x, dist (z u) (z x) ≤ R * period (2*n))
    {x u v : X} (a : u ∈ Y.atPoint x ∩ vectorCell e n g z h w)
    (b : v ∈ Y.atPoint x ∩ vectorCell e n g z h w) :
    dist ((g u).2.symm (z x)) ((g v).2.symm (z x)) ≤
      ((Fintype.card ι+2*R+1:ℕ):ℝ)*period n := by
  have small : period (2*n) ≤ period n := tolerance_anti (Nat.cast_le.mpr (by omega))
  have dn (t : X) (ht : t ∈ Y.atPoint x) : dist (z t) (z x) ≤ R * period n :=
    (near _ _ ht).trans (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _))
  refine (dist_triangle4 _ ((g u).2.symm (z u)) ((g v).2.symm (z v)) _).trans ?_
  rw [(g u).2.symm.isometry.dist_eq,(g v).2.symm.isometry.dist_eq,dist_comm (z x)]
  push_cast
  linarith only [dn u a.1,dn v b.1,vector_close a.2 b.2,period_pos n]

variable [LinearOrder ι] [Nonempty ι]

theorem vector_bound (μ : Measure X) [IsProbabilityMeasure μ] (e : OrthonormalBasis ι ℝ E)
    (g : X → Motion E) (Y : Cells X) (n : ℕ) (α : ℝ) (x : X)
    (z : X → E) (unit : ∀ y, ‖z y‖ = 1)
    (near : ∀ y, ∀ u ∈ Y.atPoint y, dist (z u) (z y) ≤ R * period (2*n))
    (h : ℤ) (w : ι → ℤ) :
    μ.real ((vectorCell e n g z h w \
      heavy μ (record e n g) Y (((rank ι : ℝ)-α)*n)) ∩ Y.atPoint x) ≤
        (quota E ι (Fintype.card ι+2*R+1) * tolerance (((Fintype.card ι:ℝ)-α)*n)) *
          μ.real (Y.atPoint x) := by
  have d : 1 ≤ Fintype.card ι+2*R+1 := by omega
  apply local_bound
  apply Motion.listed e g Y n α _ d
  intro y
  refine ⟨z y,unit y,?_⟩
  intro u a v b
  refine ⟨?_,vector_drift near a b⟩
  exact (Phase.close (a.2.1.trans b.2.1.symm)).trans
    (le_mul_of_one_le_left (period_pos n).le (by exact_mod_cast d))

end Pulse

end CutOverlaps.Lorentz
end

/-! Sections 6.2.1 and 6.2.2. A single cut law and spelling label work simultaneously for all points, all positive flag cutoffs, and all output directions. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.Lorentz
open Motion Pulse

namespace Pulse
open Components Angles Phase

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {Ω : Set E} {f : A → Lift E} {o : E}

variable {N m : ℕ}

def flag (e : OrthonormalBasis ι ℝ E) (f : A → Lift E) (μ : Measure (Word A m))
    (b N : ℕ) (y : E) (α : ℝ) :=
  heavy μ (record e N (field f y)) (caps A b m) (((rank ι:ℝ)-α)*N)

/-- All estimates hold for one law, chosen before the cutoff α or any target vector. -/
structure Reading (q : Core Ω f) (e : OrthonormalBasis ι ℝ E)
    (ε : ℝ) (b N R : ℕ) (μ : Measure (Word A m)) : Prop where
  localize : ∀ u v : Word A m, v ∈ (caps A b m).atPoint u →
    ∀ x ∈ q.I, ∀ y ∈ q.I, dist ((word f u).value x) ((word f v).value y) ≤ period (2*N)
  rich : ∀ y ∈ q.I, ((rank ι:ℝ)-ε)*N ≤
    Cells.entropy μ univ (record e N (field f y)) (caps A b m)
  mass : ∀ y ∈ q.I, ∀ α : ℝ, 0 < α →
    μ.real (flag e f μ b N y α) ≤ ε/α + ((R:ℝ)+1)*Real.logb 2 (N+1)/(α*N)
  vector : ∀ y ∈ q.I, ∀ (α : ℝ) (u : Word A m) (J : ℕ)
    (z : Word A m → E), (∀ v, ‖z v‖ = 1) →
    (∀ v, ∀ t ∈ (caps A b m).atPoint v, dist (z t) (z v) ≤ J * period (2*N)) →
    ∀ (h : ℤ) (w : ι → ℤ),
      μ.real ((vectorCell e N (field f y) z h w \ flag e f μ b N y α) ∩
        (caps A b m).atPoint u) ≤
      (quota E ι (Fintype.card ι+2*J+1) * tolerance (((Fintype.card ι:ℝ)-α)*N)) *
        μ.real ((caps A b m).atPoint u)

omit [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] in
theorem field_eq [Nontrivial E] (q : Core Ω f) (y : E) (hy : y ∈ q.I) (u : Word A m) :
    (field f y u).1.toAdd = Real.log ‖fderiv ℝ (word f u).value y‖ ∧
    ∀ v : E, (field f y u).2 v =
      ‖fderiv ℝ (word f u).value y‖⁻¹ • (fderiv ℝ (word f u).value y) v := by
  have nz := regular q u hy
  rw [(word f u).derivative_norm nz]
  exact ⟨rfl,(word f u).orth_apply nz⟩

/-- The derivative law and its sharp finite-scale flag, with exactly the original
stationary input. Certified means a fixed-length marginal of a bounded-height
binary tree of independent cuts of the given process. -/
theorem derivative_law (q : Core Ω f) (ho : o ∈ Ω)
    (span : hull (range (Core.point f o)) = ⊤)
    (moves : ¬ ∃ v : Option E, ∀ i, (f i).act v = v)
    (e : OrthonormalBasis ι ℝ E) (p : Process A) (hp : p.Positive)
    {ε : ℝ} (pe : 0 < ε) :
    ∃ k C R : ℕ, ∀ᶠ N : ℕ in atTop, ∃ (m b : ℕ) (μ : Measure (Word A m)),
      Certified p k μ ∧ m ≤ C*N ∧ b ≤ m ∧ Reading q e ε b N R μ := by
  have pos : 0 < (rank ι:ℝ) := by
    exact_mod_cast (show 0 < rank ι from Fintype.card_pos)
  let η := min (ε/5) ((rank ι:ℝ)/2)
  have small : 0 < η := lt_min (by positivity) (half_pos pos)
  have lt : η < rank ι := (min_le_right ..).trans_lt (half_lt_self pos)
  have margin : 5*η ≤ ε := by linarith only [show η ≤ ε/5 from min_le_left ..]
  obtain ⟨k,C,rich⟩ := fill q ho span moves e p hp small lt
  obtain ⟨M,pm,height⟩ := height_limit q C
  let R := quota E ι 1*M^rank ι+rank ι
  refine ⟨k,C,R,?_⟩
  filter_upwards [rich,eventually_gt_atTop 0] with N lev pn
  obtain ⟨m,b,μ,h,len,long,d,score⟩ := lev
  haveI := h.prob
  have good (y : E) (hy : y ∈ q.I) : ((rank ι:ℝ)-ε)*N ≤ grade e f y b N μ :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left margin _) (Nat.cast_nonneg _)).trans
      (score y hy)
  refine ⟨m,b,μ,h,len,long,fun _ _ same _ hx _ hy => (caps_close q long same hx hy).trans
    d.narrow,good,?_,?_⟩
  · intro y hy α pa
    apply flag_bound _ _ pn pa _ (good y hy) (R := R)
    have top := strip e N _ (Nat.mul_pos pm pn) (height N pn len y hy)
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr top) (tolerance_pos _).le).trans
      (count_allowance _ _ _ _ pn)
  · intro y _ α u J z unit near h w
    exact Pulse.vector_bound μ e _ _ _ α u z unit near h w

end Pulse

end CutOverlaps.Lorentz
end
