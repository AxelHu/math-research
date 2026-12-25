import CutOverlaps.RotationSmoothing

/-! Independent products with a marked number of spread factors.
The deterministic elements between marked factors are arbitrary. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Pool
open Orbit Rotor CompactTurn
open InnerProductSpace
open Regular
open Offer Cone
open Sieve
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ}
variable {I : Type*} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ} {D η : ℝ}
variable {n : ℕ} {U : (Γ → ℝ) → Γ → ℝ}

inductive Steps (μ : Measure Γ) (r : ℝ) (I : Type*) [Fintype I] :
    ℕ → ((Γ → ℝ) → Γ → ℝ) → Prop where
  | empty : Steps μ r I 0 id
  | fixed {n U} (a : Γ) (tail : Steps μ r I n U) :
      Steps μ r I n (fun f x => U f (x*a))
  | random {n U} {q : I → ℝ} {p : I → Γ} (good : Spread μ r q p)
      (tail : Steps μ r I n U) : Steps μ r I (n+1) (fun f => act q p (U f))

def trans (a : Γ) (f : Γ → ℝ) (x : Γ) := f (x*a)

omit [IsProbabilityMeasure μ] in
theorem trans_test (a : Γ) (h : Sieve.Test μ B r f) : Sieve.Test μ B r (trans a f) := by
  refine ⟨⟨h.prob.cont.comp (continuous_id.mul continuous_const),fun _ => h.prob.nn _,
    (integral_mul_right_eq_self f a).trans h.prob.mean⟩,fun _ => h.upper _,?_⟩
  intro x y
  simpa only [Bi.right] using h.vary (x*a) (y*a)

omit [Bi Γ] [IsProbabilityMeasure μ] in
theorem trans_var (μ : Measure Γ) [μ.IsHaarMeasure] (a : Γ) (f : Γ → ℝ) :
    variance μ (trans a f) = variance μ f :=
  integral_mul_right_eq_self (fun x => (fluct f x)^2) _

omit [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [BorelSpace Γ] [CompactSpace Γ]
    [IsTopologicalGroup Γ] in
theorem trans_cone (μ : Measure Γ) (s : ℝ) (a y : Γ) :
    trans a (cone μ s y) = cone μ s (y*a⁻¹) := by
  funext z
  simpa only [mul_inv_cancel_right] using (cone_right μ s y (z*a) a⁻¹).symm

omit [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [BorelSpace Γ] [CompactSpace Γ]
    [IsTopologicalGroup Γ] in
theorem act_cone (μ : Measure Γ) (s : ℝ) (q : I → ℝ) (p : I → Γ) (y : Γ) :
    act q p (cone μ s y) = narrow μ s q (fun i => y*(p i)⁻¹) := by
  funext z
  exact congrArg (mean q) (funext fun i => congrFun (trans_cone μ s (p i) y) z)

def budget (k : ℕ) : ℝ := 2 * (3/4:ℝ)^k + 8/1024

theorem budget_small {k : ℕ} (big : 16 ≤ k) : budget k ≤ 1/32 := by
  unfold budget
  have le := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num) big
  linarith only [le]

structure State (μ : Measure Γ) (r s B : ℝ) (n : ℕ) (f : Γ → ℝ) : Prop where
  zero : n = 0 → ∃ y, f = cone μ s y
  smooth : 0 < n → Sieve.Test μ B r f
  bound : ∀ k, n = k+2 → variance μ f ≤ budget k


end Pool
end CutOverlaps.Dictionary.MetricCode
end

/-! The action of a finite independent product, in the same
multiplication order as the word. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Pool
open Orbit Rotor CompactTurn
open InnerProductSpace
open Regular
open Offer Cone
open Sieve
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ}
variable {I : Type*} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ} {D η : ℝ}
variable {n : ℕ} {U : (Γ → ℝ) → Γ → ℝ}

section Ordered

variable {k : ℕ} {G : Type*} [Group G]

def read (p : Fin k → I → G) (w : Fin k → I) :=
  (List.ofFn (fun i => p i (w i))).prod

def march (q : Fin k → I → ℝ) (p : Fin k → I → G) (f : G → ℝ) (x : G) :=
  mean (Offer.product q) fun w => f (x * read p w)

omit [Fintype I] in
theorem read_cons (p : Fin (k+1) → I → G) (i : I) (w : Fin k → I) :
    read p (Fin.cons i w) = p 0 i * read (fun j => p j.succ) w := by
  unfold read
  rw [List.ofFn_succ,List.prod_cons]
  simp only [Fin.cons_zero,Fin.cons_succ]

theorem march_zero (q : Fin 0 → I → ℝ) (p : Fin 0 → I → G) :
    march q p = id := by
  funext f x
  simp [march,Offer.product,mean,read]

theorem march_cons (q : Fin (k+1) → I → ℝ) (p : Fin (k+1) → I → G) :
    march q p = fun f => act (q 0) (p 0)
      (march (fun j => q j.succ) (fun j => p j.succ) f) := by
  funext f x
  let F (w) := Offer.product q w * f (x * read p w)
  change ∑ w, F w = _
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _ => I)) F,Fintype.sum_prod_type]
  change ∑ i, ∑ w : Fin k → I, F (Fin.cons i w) = _
  unfold F act march mean
  simp only [Offer.product,read_cons,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
    mul_assoc,Finset.mul_sum]

end Ordered

omit [Bi Γ] [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [BorelSpace Γ]
    [CompactSpace Γ] [IsTopologicalGroup Γ] in
theorem steps_of_sum {k : ℕ} (q : Fin k → I → ℝ) (p : Fin k → I → Γ)
    (c : Fin k → ℕ) (marked : ∀ i, (c i = 1 ∧ Spread μ r (q i) (p i)) ∨
      (c i = 0 ∧ ∃ t, q i = Offer.point t)) :
    Steps μ r I (∑ i, c i) (march q p) := by
  induction k with
  | zero => rw [march_zero,Fintype.sum_empty]; exact Steps.empty
  | succ k ih =>
    let u := march (fun j : Fin k => q j.succ) (fun j => p j.succ)
    have tail := ih (fun j => q j.succ) (fun j => p j.succ)
      (fun j => c j.succ) (fun j => marked j.succ)
    rw [march_cons,Fin.sum_univ_succ]
    rcases marked 0 with ⟨one,good⟩|⟨zero,t,eq⟩
    · rw [one,add_comm]
      exact Steps.random good tail
    rw [zero,zero_add,eq]
    have h : (fun f => act (Offer.point t) (p 0) (u f)) = (fun f x => u f (x*p 0 t)) := by
      funext f x
      exact point_mean t (fun i => u f (x*p 0 i))
    rw [h]
    exact Steps.fixed _ tail


end Pool
end CutOverlaps.Dictionary.MetricCode
end

/-! The inverse factor moves the action to the first test. This uses
only Haar invariance and integration of finite sums. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Pool
open Orbit Rotor CompactTurn
open InnerProductSpace
open Regular
open Offer Cone
open Sieve
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ}
variable {I : Type*} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ} {D η : ℝ}
variable {n : ℕ} {U : (Γ → ℝ) → Γ → ℝ}

omit [Bi Γ] [IsProbabilityMeasure μ] in
theorem transpose (μ : Measure Γ) [μ.IsHaarMeasure] (f g : Γ → ℝ) (a : Γ) :
    (∫ z, f z * trans a g z ∂μ) = ∫ z, trans a⁻¹ f z * g z ∂μ := by
  rw [←integral_mul_right_eq_self (fun z => trans a⁻¹ f z * g z) a]
  simp only [trans,mul_inv_cancel_right]

omit [Bi Γ] in
theorem reverse (μ : Measure Γ) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (q : I → ℝ) (p : I → Γ) (cf : Continuous f) (cg : Continuous g) :
    (∫ z, f z * act q p g z ∂μ) = ∫ z, act q (fun i => (p i)⁻¹) f z * g z ∂μ := by
  have l (i) : Continuous (fun z => g (z*p i)) := cg.comp (continuous_id.mul continuous_const)
  have r (i) : Continuous (fun z => f (z*(p i)⁻¹)) := cf.comp (continuous_id.mul continuous_const)
  unfold act
  rw [mean_cost μ q r cg,cost_mean μ q l cf]
  exact congrArg (mean q) (funext fun i => transpose μ f g (p i))

omit [IsProbabilityMeasure μ] in
theorem exchange (μ : Measure Γ) [μ.IsHaarMeasure] (s : ℝ) (x a : Γ) (f : Γ → ℝ) :
    (∫ z, cone μ s x z * f (z*a) ∂μ) = ∫ z, cone μ s (x*a) z * f z ∂μ := by
  have h := transpose μ (cone μ s x) f a
  rw [trans_cone,inv_inv] at h
  exact h

theorem integral_act (μ : Measure Γ) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (s : ℝ) (x : Γ) (q : I → ℝ) (p : I → Γ) (cf : Continuous f) :
    (∫ z, cone μ s x z * act q p f z ∂μ) =
      ∫ z, narrow μ s q (fun i => x*p i) z * f z ∂μ := by
  rw [reverse μ q p (cone_cont μ _ _) cf,act_cone]
  simp only [inv_inv]

omit [Bi Γ] [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [CompactSpace Γ]
    [BorelSpace Γ] in
theorem Steps.continuous (step : Steps μ r I n U) (cf : Continuous f) :
    Continuous (U f) := by
  induction step with
  | empty => exact cf
  | fixed _ _ ih => exact ih.comp (continuous_id.mul continuous_const)
  | @random n U q p _ _ ih =>
    exact mean_cont q (u := fun i z => U f (z*p i))
      (fun _ => ih.comp (continuous_id.mul continuous_const))


end Pool
end CutOverlaps.Dictionary.MetricCode
end

/-! One success regularizes a point, two give a variance bound, and
further successes contract the variance. Fixed slots do not change it. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Pool
open Orbit Rotor CompactTurn
open InnerProductSpace
open Regular
open Offer Cone
open Sieve
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ}
variable {I : Type*} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ} {D η : ℝ}
variable {n : ℕ} {U : (Γ → ℝ) → Γ → ℝ}

structure Window (μ : Measure Γ) (r s B : ℝ) : Prop where
  stable : Sieve.Stable μ B (1/1024) r
  narrow : ∃ θ D : ℝ, 0 < θ ∧ 0 < D ∧ Dominance μ θ D ∧ s = θ*r ∧ B = Sieve.price D θ

theorem Window.first (win : Window μ r s B) (h : Spread μ r q p) :
    Sieve.Test μ B r (Sieve.narrow μ s q p) := by
  obtain ⟨θ,D,pt,pd,dom,rfl,rfl⟩ := win.narrow
  exact h.small win.stable.1 pd pt dom

omit [IsProbabilityMeasure μ] in
theorem State.fixed (old : State μ r s B n f) (a : Γ) :
    State μ r s B n (trans a f) := by
  refine ⟨?_,fun pos => trans_test a (old.smooth pos),?_⟩
  · intro hn
    obtain ⟨y,rfl⟩ := old.zero hn
    exact ⟨_,trans_cone μ s a y⟩
  intro k hk
  rw [trans_var]
  exact old.bound k hk

theorem State.random [PreconnectedSpace Γ] (old : State μ r s B n f)
    (win : Window μ r s B) (h : Spread μ r q p) :
    State μ r s B (n+1) (act q p f) := by
  refine ⟨by omega,?_,?_⟩
  · intro _
    by_cases z : n = 0
    · obtain ⟨y,rfl⟩ := old.zero z
      rw [act_cone]
      exact win.first (h.inverse.pre y)
    exact (old.smooth (Nat.pos_of_ne_zero z)).act_test h.prob _
  intro k hk
  have ok := old.smooth (by omega)
  cases k with
  | zero =>
    apply (initial win.stable h ok).trans
    norm_num [budget]
  | succ k =>
    have prev := old.bound k (by omega)
    apply (improve win.stable h ok).trans
    unfold budget at prev ⊢
    rw [pow_succ]
    linarith only [prev]

theorem Steps.state [PreconnectedSpace Γ] (steps : Steps μ r I n U)
    (win : Window μ r s B) (y : Γ) :
    State μ r s B n (U (cone μ s y)) := by
  induction steps with
  | empty => exact ⟨fun _ => ⟨y,rfl⟩,by omega,by intro k;omega⟩
  | fixed a _ ih => exact ih.fixed a
  | random h _ ih => exact ih.random win h

omit [Bi Γ] [IsTopologicalGroup Γ] [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    [BorelSpace Γ] [CompactSpace Γ] in
theorem State.fine (old : State μ r s B n f) (enough : 18 ≤ n) :
    variance μ f ≤ 1/32 :=
  (old.bound (n-2) (by omega)).trans (budget_small (by omega))


end Pool
end CutOverlaps.Dictionary.MetricCode
end

/-! The double smoothing can be taken at the two ends, even with
fixed factors at arbitrary intermediate positions. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Pool
open Orbit Rotor CompactTurn
open InnerProductSpace
open Regular
open Offer Cone
open Sieve
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ}
variable {I : Type*} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ} {D η : ℝ}
variable {n : ℕ} {U : (Γ → ℝ) → Γ → ℝ}

theorem Steps.convolve (step : Steps μ r I n U) (s : ℝ) (x y : Γ) :
    U (double μ s y) x = ∫ z, cone μ s x z * U (cone μ s y) z ∂μ := by
  induction step generalizing x with
  | empty => exact double_symm μ s y x
  | fixed a _ ih =>
    simp only [ih,exchange μ s x a]
  | @random n U q p _ tail ih =>
    have cf := tail.continuous (cone_cont μ s y)
    rw [integral_act μ s x q p cf]
    unfold Sieve.narrow
    rw [mean_cost μ q (fun i => cone_cont μ s (x*p i)) cf]
    exact congrArg (mean q) (funext fun i => ih (x*p i))

theorem Steps.pair (step : Steps μ r I n U) (s : ℝ) (x y : Γ) (q : I → ℝ) (p : I → Γ) :
    act q p (U (double μ s y)) x =
      ∫ z, narrow μ s q (fun i => x*p i) z * U (cone μ s y) z ∂μ := by
  have cf := step.continuous (cone_cont μ s y)
  unfold Sieve.narrow
  rw [mean_cost μ q (fun i => cone_cont μ s (x*p i)) cf]
  exact congrArg (mean q) (funext fun i => step.convolve s (x*p i) y)


end Pool
end CutOverlaps.Dictionary.MetricCode
end

/-! Twenty spread factors suffice, independently of the chosen ratio
between the input and the output smoothing radii. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Pool
open Orbit Rotor CompactTurn
open InnerProductSpace
open Regular
open Offer Cone
open Sieve
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ}
variable {I : Type*} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ} {D η : ℝ}
variable {n : ℕ} {U : (Γ → ℝ) → Γ → ℝ}

variable [PreconnectedSpace Γ]

theorem Steps.mixed (steps : Steps μ r I n U) (win : Window μ r s B)
    (enough : 19 ≤ n) (hf : Sieve.Test μ B r f) (y : Γ) :
    |(∫ z, f z * U (cone μ s y) z ∂μ) - 1| ≤ 1/4 := by
  induction steps generalizing f with
  | empty => omega
  | @fixed n U a _ ih =>
    have h := ih enough (trans_test a⁻¹ hf)
    rw [←transpose μ f (U (cone μ s y)) a] at h
    exact h
  | @random n U q p good tail _ =>
    have right := tail.state win y
    have hg := right.smooth (by omega)
    have left := hf.act_test good.prob (fun i => (p i)⁻¹)
    have lv : variance μ (act q (fun i => (p i)⁻¹) f) ≤ 2 :=
      (initial win.stable good.inverse hf).trans (by norm_num)
    have rv := right.fine (by omega)
    rw [reverse μ _ _ hf.prob.cont hg.prob.cont]
    have hi := (left.prob.covariance hg.prob).trans
      (mul_le_mul lv rv (variance_nonneg _ _) (by norm_num))
    apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 1/4)
    rw [sq_abs]
    exact hi.trans_eq (by norm_num)

theorem Steps.uniform (steps : Steps μ r I n U) (win : Window μ r s B)
    (enough : 20 ≤ n) (x y : Γ) : |U (double μ s y) x - 1| ≤ 1/4 := by
  induction steps generalizing x with
  | empty => omega
  | fixed a _ ih => exact ih enough (x*a)
  | @random n U q p good tail _ =>
    change |act q p (U (double μ s y)) x - 1| ≤ 1/4
    rw [tail.pair s x y q p]
    exact tail.mixed win (by omega) (win.first (good.pre x)) y


end Pool
end CutOverlaps.Dictionary.MetricCode
end

/-! Fixed relative improvement with a scale threshold allowed to depend
on the desired improvement. The required count of spread slots is absolute. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Pool
open Orbit Rotor CompactTurn
open InnerProductSpace
open Regular
open Offer Cone
open Sieve
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ}
variable {I : Type*} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ} {D η : ℝ}
variable {n : ℕ} {U : (Γ → ℝ) → Γ → ℝ}

def Good (μ : Measure Γ) (r s : ℝ) := ∃ B, Window μ r s B

theorem gain (input : Sieve.Input μ) (pos : 0 < θ) (small : θ ≤ 1/4) :
    ∃ a : ℝ, 0 < a ∧ ∀ r, 0 < r → r ≤ a → Good μ r (θ*r) := by
  obtain ⟨D,pd,dom⟩ := Cone.dominance input.ratios pos small
  obtain ⟨a,pa,ok⟩ := Sieve.stable input (price_pos pd pos)
    (by norm_num : (0:ℝ) < 1/1024)
  exact ⟨a,pa,fun r pr le => ⟨_,ok r pr le,θ,D,pos,pd,dom,rfl,rfl⟩⟩

theorem smooth [PreconnectedSpace Γ] (good : Good μ r s) {k : ℕ}
    (q : Fin k → I → ℝ) (p : Fin k → I → Γ) (V : Finset (Fin k))
    (many : 20 ≤ V.card) (marked : ∀ i ∈ V, Spread μ r (q i) (p i))
    (fixed : ∀ i, i ∉ V → ∃ t, q i = Offer.point t) (y : Γ) :
    |broad μ s (Offer.product q) (read p) y - 1| ≤ 1/4 := by
  obtain ⟨B,win⟩ := good
  let c (i : Fin k) : ℕ := if i ∈ V then 1 else 0
  have flags (i) : (c i = 1 ∧ Spread μ r (q i) (p i)) ∨
      (c i = 0 ∧ ∃ t, q i = Offer.point t) := by
    by_cases mem : i ∈ V
    · exact Or.inl ⟨if_pos mem,marked i mem⟩
    exact Or.inr ⟨if_neg mem,fixed i mem⟩
  have size : (∑ i, c i) = V.card := by
    simp [c]
  have hit := (steps_of_sum q p c flags).uniform win (many.trans_eq size.symm) 1 y
  simp only [march,one_mul] at hit
  simpa only [broad,double_symm μ s y] using hit


end Pool
end CutOverlaps.Dictionary.MetricCode
end
