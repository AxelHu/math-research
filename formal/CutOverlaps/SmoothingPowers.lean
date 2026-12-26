import CutOverlaps.PassageDuality
import CutOverlaps.PassageSpeed
import CutOverlaps.SmoothingContraction

/-! For fixed height and tolerance the same contraction applies at all sufficiently small scales. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open InnerProductSpace Regular Offer Cone Sieve
namespace Cascade

variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ} {m l n k : ℕ}
    {I : Type*} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ}
    {D η ε M : ℝ}

open Pool
variable [PreconnectedSpace Γ]

universe u
structure Start (μ : Measure Γ) (M B ε b r : ℝ) : Prop where
  pos : 0 < r
  cost : 0 < B
  floor : 0 < ε
  small : B * ε ≤ 1/2
  lower : 0 ≤ b
  upper : b < 1
  test : ∀ {I : Type u} [Fintype I] {q : I → ℝ} {p : I → Γ},
    Wide μ M r q p → Sieve.Test μ B r (narrow μ (1/4*r) q p)
  improve : ∀ {I : Type u} [Fintype I] {q : I → ℝ} {p : I → Γ},
    Wide μ M r q p → ∀ {g : Γ → ℝ}, Sieve.Test μ B r g →
      variance μ (act q p g) ≤ b * variance μ g + (1-b) * ε

theorem start (hm : 1 ≤ M) (input : Sieve.Input μ) :
    ∃ B ε b a : ℝ, 0 < a ∧ ∀ r, 0 < r → r ≤ a → Start μ M B ε b r := by
  have pm := zero_lt_one.trans_le hm
  obtain ⟨m,many⟩ := exists_nat_gt (2*M)
  have pos : 0 < m := Nat.cast_pos.mp ((by positivity : 0 < 2*M).trans many)
  have pt : (0:ℝ) < 1/4 := by norm_num
  obtain ⟨D,pd,dom⟩ := dominance input.ratios pt le_rfl
  let B := M * Sieve.price D (1/4)
  have pb : 0 < B := mul_pos pm (Sieve.price_pos pd pt)
  let ε := 1/2/B
  have pe : 0 < ε := div_pos (by norm_num) pb
  have pl := loss_pos pos
  let η := loss m*ε/(2*M)
  have pp : 0 < η := by unfold η; positivity
  obtain ⟨a,pa,ok⟩ := Sieve.stable input pb pp
  refine ⟨B,ε,1-loss m,a,pa,fun r pr le =>
    ⟨pr,pb,pe,?_,sub_nonneg.mpr (loss_one pos),sub_lt_self _ pl,?_,?_⟩⟩
  · exact (mul_div_cancel₀ _ pb.ne').le
  · intro I inst q p h
    exact h.test hm pr pd pt dom
  intro I inst q p h g hg
  apply (Cascade.improve h hm (ok r pr le) hg pos many.le).trans_eq
  unfold η
  field_simp
  ring
end Cascade
end CutOverlaps.Dictionary.MetricCode
end

/-! The first and last factors supply controlled cone averages. The intervening factors reduce their variance. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open InnerProductSpace Regular Offer Cone Sieve
namespace Cascade

universe u v
variable {Γ : Type v} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ} {m l n k : ℕ}
    {I : Type u} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ}
    {D η ε M : ℝ}

open Pool
variable {b : ℝ}

theorem Start.decay (win : Start.{u,v} μ M B ε b r)
    (q : Fin (n+1) → I → ℝ) (p : Fin (n+1) → I → Γ)
    (all : ∀ i, Wide μ M r (q i) (p i)) (y : Γ) :
    Sieve.Test μ B r (march q p (cone μ (1/4*r) y)) ∧
    variance μ (march q p (cone μ (1/4*r) y)) ≤ b^n * B + ε := by
  induction n with
  | zero =>
    rw [march_cons,march_zero]
    simp only [id_eq,act_cone]
    have h := win.test ((all 0).inverse.pre y)
    refine ⟨h,(h.prob.var_upper h.upper).trans ?_⟩
    have := win.floor
    rw [pow_zero]
    linarith
  | succ n ih =>
    rw [march_cons]
    obtain ⟨hg,prev⟩ := ih (fun i => q i.succ) (fun i => p i.succ) (fun i => all i.succ)
    refine ⟨hg.act_test (all 0).prob _,(win.improve (all 0) hg).trans ?_⟩
    apply (add_le_add (mul_le_mul_of_nonneg_left prev win.lower) le_rfl).trans_eq
    ring
end Cascade
end CutOverlaps.Dictionary.MetricCode
end

/-! A block of bounded-height factors has absolute height at most two at a fixed fraction of the original scale. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open InnerProductSpace Regular Offer Cone Sieve
namespace Cascade

universe u v
variable {Γ : Type v} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ} {m l n k : ℕ}
    {I : Type u} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ}
    {D η ε M : ℝ}

open Pool
variable {b : ℝ}

theorem Start.block (win : Start.{u,v} μ M B ε b r)
    (q : Fin (n+2) → I → ℝ) (p : Fin (n+2) → I → Γ)
    (all : ∀ i, Wide μ M r (q i) (p i)) (small : b^n * B ≤ ε) :
    Spread μ (1/4*r) (Offer.product q) (Pool.read p) := by
  refine ⟨product_law (fun i => (all i).prob),fun y => ?_⟩
  rw [pairing]
  let u := fun i : Fin (n+1) => q i.succ
  let v := fun i : Fin (n+1) => p i.succ
  let f := narrow μ (1/4*r) (q 0) (p 0)
  let g := march u v (cone μ (1/4*r) y)
  have hf : Sieve.Test μ B r f := win.test (all 0)
  obtain ⟨hg,vg⟩ := win.decay u v (fun i => all i.succ) y
  have low : variance μ f ≤ B :=
    (hf.prob.var_upper hf.upper).trans (sub_le_self _ zero_le_one)
  have hi : variance μ g ≤ 2*ε := vg.trans (by linarith only [small])
  have a : B*(2*ε) ≤ 1 := by linarith only [win.small]
  have bound := (hf.prob.covariance hg.prob).trans
    ((mul_le_mul low hi (variance_nonneg _ _) win.cost.le).trans a)
  let c := ∫ z, f z * g z ∂μ
  change c ≤ 5/2
  change (c - 1)^2 ≤ 1 at bound
  nlinarith only [bound]
end Cascade
end CutOverlaps.Dictionary.MetricCode
end

/-! Split a product into two consecutive blocks without identifying their alphabets with the group. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open InnerProductSpace Regular Offer Cone Sieve
namespace Cascade

universe u v
variable {Γ : Type v} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ} {m l n k : ℕ}
    {I : Type u} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ}
    {D η ε M : ℝ}

open Pool
variable {b : ℝ}

omit [IsTopologicalGroup Γ] [Bi Γ] [BorelSpace Γ] [CompactSpace Γ]
   [IsProbabilityMeasure μ] [μ.IsHaarMeasure] in
theorem split (q : Fin (k+n) → I → ℝ) (p : Fin (k+n) → I → Γ)
    (ok : ∀ i, Wide μ M r (q i) (p i)) :
    ∃ (a : Fin n → I → ℝ) (x : Fin n → I → Γ)
      (b : Fin k → I → ℝ) (y : Fin k → I → Γ),
      (∀ i, Wide μ M r (a i) (x i)) ∧ (∀ i, Wide μ M r (b i) (y i)) ∧
      march q p = march a x ∘ march b y := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0,Fin.elim0,q,p,fun i => Fin.elim0 i,ok,?_⟩
    rw [march_zero]
    rfl
  | succ n ih =>
    obtain ⟨a,x,b,y,u,v,e⟩ := ih (fun i => q i.succ) (fun i => p i.succ) (fun i => ok i.succ)
    refine ⟨Fin.cons (q 0) a,Fin.cons (p 0) x,b,y,?_,v,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using ok 0
      simpa only [Fin.cons_succ] using u j
    rw [march_cons,march_cons (Fin.cons _ _)]
    simp only [Fin.cons_zero,Fin.cons_succ]
    exact congrArg (fun U : (Γ → ℝ) → Γ → ℝ => fun f => act (q 0) (p 0) (U f)) e
end Cascade
end CutOverlaps.Dictionary.MetricCode
end

/-! A statement uniform over finite alphabets can be reapplied to independent blocks of any fixed size. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open InnerProductSpace Regular Offer Cone Sieve
namespace Cascade

universe u v
variable {Γ : Type v} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ} {m l n k : ℕ}
    {I : Type u} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ}
    {D η ε M : ℝ}

open Pool
variable {b : ℝ}

def Reach (μ : Measure Γ) (M r : ℝ) (n : ℕ) (s : ℝ) : Prop :=
  ∀ (I : Type u) [Fintype I] (q : Fin n → I → ℝ) (p : Fin n → I → Γ),
    (∀ i, Wide μ M r (q i) (p i)) → Spread μ s (Offer.product q) (Pool.read p)

omit [IsTopologicalGroup Γ] [Bi Γ] [BorelSpace Γ] [CompactSpace Γ]
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] in
theorem group (reach : Reach.{u,v} μ M r n s)
    (q : Fin (n*k) → I → ℝ) (p : Fin (n*k) → I → Γ)
    (ok : ∀ i, Wide μ M r (q i) (p i)) :
    ∃ (a : Fin k → (Fin n → I) → ℝ) (x : Fin k → (Fin n → I) → Γ),
      (∀ i, Spread μ s (a i) (x i)) ∧ march q p = march a x := by
  induction k with
  | zero =>
    refine ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,?_⟩
    rw [march_zero,march_zero]
  | succ k ih =>
    obtain ⟨a,x,b,y,u,v,e⟩ := Cascade.split (n := n) (k := n*k) q p ok
    obtain ⟨w,t,f,h⟩ := ih b y v
    refine ⟨Fin.cons (Offer.product a) w,Fin.cons (Pool.read x) t,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using reach I a x u
      simpa only [Fin.cons_succ] using f j
    rw [e,h,march_cons (Fin.cons _ _)]
    simp only [Fin.cons_zero,Fin.cons_succ]
    rfl
end Cascade
end CutOverlaps.Dictionary.MetricCode
end

/-! The number of factors needed to start the iteration is independent of the final accuracy. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open InnerProductSpace Regular Offer Cone Sieve
namespace Cascade

universe u v
variable {Γ : Type v} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ} {m l n k : ℕ}
    {I : Type u} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ}
    {D η ε M : ℝ}

open Pool
variable {b : ℝ}

variable [PreconnectedSpace Γ]

theorem first (hm : 1 ≤ M) (input : Sieve.Input μ) :
    ∃ a : ℝ, 0 < a ∧ ∃ n : ℕ, ∀ r, 0 < r → r ≤ a → Reach.{u,v} μ M r n (1/4*r) := by
  obtain ⟨B,ε,b,a,pa,ok⟩ := start.{v,u} hm input
  have w := ok a pa le_rfl
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one w.lower w.upper).mul_const B
  rw [zero_mul] at t
  obtain ⟨m,small⟩ := (t.eventually (ge_mem_nhds w.floor)).exists
  refine ⟨a,pa,m+2,fun r pr ra I inst q p all => ?_⟩
  exact (ok r pr ra).block q p all small

omit [PreconnectedSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [BorelSpace Γ] [CompactSpace Γ] [IsProbabilityMeasure μ] [μ.IsHaarMeasure] in
theorem outcome (μ : Measure Γ) (q : Fin k → I → ℝ) (p : Fin k → I → Γ) (s : ℝ) (y : Γ) :
    broad μ s (Offer.product q) (Pool.read p) y = march q p (double μ s y) 1 := by
  simp only [broad,march,one_mul,double_symm μ s y]

theorem Reach.improve (reach : Reach.{u,v} μ M r n s) {t : ℝ} (good : Pool.Good μ s t) :
    Reach.{u,v} μ M r (n*20) t := by
  intro I inst q p all
  obtain ⟨a,x,h,eq⟩ := Cascade.group reach q p all
  refine ⟨product_law (fun i => (all i).prob),fun y => ?_⟩
  have hi := Pool.smooth good a x Finset.univ (by simp) (fun i _ => h i)
    (fun i hi => False.elim (hi (Finset.mem_univ _))) y
  rw [outcome,eq,← outcome]
  linarith only [(abs_le.mp hi).2]
end Cascade
end CutOverlaps.Dictionary.MetricCode
end

/-! The final smoothing step has arbitrarily small error, fixed before choosing the scale. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open InnerProductSpace Regular Offer Cone Sieve
namespace Cascade

universe u v
variable {Γ : Type v} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ} {m l n k : ℕ}
    {I : Type u} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ}
    {D η ε M : ℝ}

open Pool
variable {b : ℝ}

def Uniform (μ : Measure Γ) (M r : ℝ) (n : ℕ) (s ε : ℝ) : Prop :=
  ∀ (I : Type u) [Fintype I] (q : Fin n → I → ℝ) (p : Fin n → I → Γ),
    (∀ i, Wide μ M r (q i) (p i)) → ∀ y, |broad μ s (Offer.product q) (Pool.read p) y - 1| ≤ ε

variable [PreconnectedSpace Γ]

theorem Reach.finish (reach : Reach.{u,v} μ M r n s) {t : ℝ}
    (win : Whirl.Sharp μ s t η) (pe : 0 < ε)
    (small : 2 * (2 * (3/4:ℝ)^l + 8*η) ≤ ε^2) :
    Uniform.{u,v} μ M r (n*(l+4)) t ε := by
  intro I inst q p all y
  obtain ⟨a,x,h,eq⟩ := Cascade.group reach q p all
  have hi := Whirl.smooth win pe small a x Finset.univ (by simp) (fun i _ => h i)
    (fun i hi => False.elim (hi (Finset.mem_univ _))) y
  rw [outcome,eq,← outcome]
  exact hi

theorem Reach.iterate (reach : Reach.{u,v} μ M r n s)
    (ps : 0 < s) (pt : 0 < θ) (lt : θ ≤ 1)
    (gain : ∀ t, 0 < t → t ≤ s → Pool.Good μ t (θ*t)) (k : ℕ) :
    Reach.{u,v} μ M r (n*20^k) (θ^k*s) := by
  induction k with
  | zero => simpa only [pow_zero,mul_one,one_mul] using reach
  | succ k ih =>
    have h := gain (θ^k*s) (by positivity)
      (mul_le_of_le_one_left ps.le (pow_le_one₀ pt.le lt))
    rw [pow_succ (20:ℕ),←mul_assoc,pow_succ' θ,mul_assoc θ]
    exact ih.improve h
end Cascade
end CutOverlaps.Dictionary.MetricCode
end

/-! Use a common dyadic gain for every intermediate radius, including radii much smaller than the original one. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open InnerProductSpace Regular Offer Cone Sieve
namespace Cascade

universe u v
variable {Γ : Type v} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ} {m l n k : ℕ}
    {I : Type u} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ}
    {D η ε M : ℝ}

open Pool
variable {b : ℝ}

def Gains (μ : Measure Γ) (d m : ℕ) : Prop :=
  0 < d ∧ 1 ≤ m ∧ ∀ j ≥ m, ∀ t : ℝ, 0 < t → t ≤ 1 / ((2:ℝ)^j)^d →
    Whirl.Sharp μ t (((2:ℝ)^j)⁻¹*t) ((2:ℝ)^j)⁻¹

theorem gains (ratios : Ratios μ)
    (speed : ∃ (C : ℝ) (e : ℕ), 0 < C ∧ ∀ m, Covar.Speeds Γ m (C*((m:ℝ)+1)^e)) :
    ∃ d m, Gains μ d m := by
  obtain ⟨d,pd,event⟩ := Whirl.gain ratios speed
  obtain ⟨m,ok⟩ := eventually_atTop.1 event
  exact ⟨d,m+1,pd,by omega, fun j hj => ok j (by omega)⟩

variable [PreconnectedSpace Γ] {d : ℕ} {R : ℝ}

theorem Gains.fine (h : Gains μ d m) (big : ((2:ℝ)^d)^m ≤ R)
    (ps : 0 < s) (sr : s ≤ 1/R)
    (reach : Reach.{u,v} μ M r n s) (D e : ℕ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ (1/2:ℝ)^e ∧ R^D*t ≤ (1/2:ℝ)^e ∧
      Reach.{u,v} μ M r (n*20^(2*d*D+e)) t := by
  obtain ⟨pd,pm,gain⟩ := h
  obtain ⟨j,mj,small,hi⟩ := dyadic pd big pm
  let X := (2:ℝ)^j
  have two : 2 ≤ X := le_self_pow₀ (by norm_num) (Nat.ne_of_gt (pm.trans mj))
  have one := (one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans big
  have le := sr.trans (one_div_le_one_div_of_le (by positivity) small)
  have low := sr.trans (one_div_le_one_div_of_le zero_lt_one one)
  rw [div_one] at low
  obtain ⟨a,b,c⟩ := iterate_bound ps low one two hi D e
  refine ⟨_,a,b,c,reach.iterate ps (by positivity) ?_ ?_ _⟩
  · exact inv_le_one_of_one_le₀ (by linarith : 1 ≤ X)
  intro t pt ts
  obtain ⟨B,win,_⟩ := gain j mj t pt (ts.trans le)
  exact ⟨B,win⟩
end Cascade
end CutOverlaps.Dictionary.MetricCode
end

/-! Additional independent factors preserve the estimate at every center. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open InnerProductSpace Regular Offer Cone Sieve
namespace Cascade

universe u v
variable {Γ : Type v} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ} {m l n k : ℕ}
    {I : Type u} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ}
    {D η ε M : ℝ}

open Pool
variable {b : ℝ}

omit [IsProbabilityMeasure μ] [CompactSpace Γ] in
theorem Uniform.more (h : Uniform.{u,v} μ M r n s ε) :
    Uniform.{u,v} μ M r (n+1) s ε := by
  intro I inst q p all y
  let a := fun i : Fin n => q i.succ
  let w := fun i : Fin n => p i.succ
  have good (x : Γ) : |march a w (double μ s y) x - 1| ≤ ε := by
    have ha := h I a w (fun i => all i.succ) (x⁻¹*y)
    have eq : march a w (double μ s y) x =
        broad μ s (Offer.product a) (Pool.read w) (x⁻¹*y) := by
      apply congrArg (mean (Offer.product a))
      funext z
      rw [double_symm]
      simpa only [mul_inv_cancel_left] using double_left μ s (Pool.read w z) (x⁻¹*y) x
    rwa [eq]
  rw [outcome,march_cons]
  let F := fun i => march a w (double μ s y) (1*p 0 i)
  have hq := (all 0).prob
  have up := hq.mean_le (F := F) (t := 1+ε)
    (fun i _ => by dsimp only [F];linarith only [(abs_le.mp (good (1*p 0 i))).2])
  have lo := hq.mean_le (F := fun i => -F i) (t := ε-1)
    (fun i _ => by dsimp only [F];linarith only [(abs_le.mp (good (1*p 0 i))).1])
  have e : mean (q 0) (fun i => -F i) = -mean (q 0) F := by simp [mean]
  rw [e] at lo
  change |mean (q 0) F - 1| ≤ ε
  rw [abs_le]
  constructor <;> linarith only [up,lo]

omit [IsProbabilityMeasure μ] [CompactSpace Γ] in
theorem Uniform.longer (h : Uniform.{u,v} μ M r n s ε) (le : n ≤ k) :
    Uniform.{u,v} μ M r k s ε := by
  induction k, le using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.more
end Cascade
end CutOverlaps.Dictionary.MetricCode
end

/-! Arbitrary polynomial precision with one common bound on the number of independent factors. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open InnerProductSpace Regular Offer Cone Sieve
namespace Cascade

universe u v
variable {Γ : Type v} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ} {m l n k : ℕ}
    {I : Type u} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ}
    {D η ε M : ℝ}

open Pool
variable {b : ℝ}

variable [PreconnectedSpace Γ] {d : ℕ} {C : ℝ}

theorem Gains.output (h : Gains μ d m) (n D : ℕ) (pc : 0 < C) (pe : 0 < ε) (M : ℝ) :
    ∃ L : ℕ, ∀ R : ℝ, ((2:ℝ)^d)^m ≤ R →
      ∀ r s : ℝ, 0 < s → s ≤ 1/R → Reach.{u,v} μ M r n s →
      ∃ t : ℝ, 0 < t ∧ C*R^D*(2*t) ≤ ε ∧ Uniform.{u,v} μ M r L t ε := by
  obtain ⟨j,mj,l,small⟩ := final_band m pe
  obtain ⟨e,high,low⟩ := fine_enough d j pc pe
  refine ⟨n*20^(2*d*D+e)*(l+4),fun R big r s ps sr reach => ?_⟩
  obtain ⟨t,pt,top,bnd,fine⟩ := h.fine big ps sr reach D e
  have sh := h.2.2 j mj t pt (top.trans high)
  have px : 0 < ((2:ℝ)^j)⁻¹ := by positivity
  have hx : ((2:ℝ)^j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  refine ⟨_,mul_pos px pt,?_,fine.finish sh pe small⟩
  have pr : 0 < R := (by positivity : 0 < ((2:ℝ)^d)^m).trans_le big
  have b := (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left pt.le hx)
    (pow_nonneg pr.le D)).trans bnd
  apply le_trans _ low
  rw [mul_assoc,mul_left_comm (R^D)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by norm_num)) pc.le
end Cascade
end CutOverlaps.Dictionary.MetricCode
end

/-! Removing a double cone costs at most twice its radius times the Lipschitz constant. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open InnerProductSpace Regular Offer Cone Sieve
namespace Cascade

universe u v
variable {Γ : Type v} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ} {m l n k : ℕ}
    {I : Type u} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ}
    {D η ε M : ℝ}

open Pool
variable {b : ℝ}

omit [IsTopologicalGroup Γ] [Bi Γ] [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    [Group Γ] in
theorem regularity (pb : 0 ≤ B) (lip : ∀ x y, |f x - f y| ≤ B * dist x y) :
    Continuous f :=
  (LipschitzWith.of_dist_le_mul (K := ⟨B,pb⟩)
    (fun x y => (Real.dist_eq (f x) (f y)).le.trans (lip x y))).continuous

theorem cone_error (hq : Offer.law q) (p : I → Γ) (ps : 0 < s)
    (pb : 0 ≤ B) (lip : ∀ x y, |f x - f y| ≤ B * dist x y) :
    |mean q (fun i => f (p i)) - (∫ z, broad μ s q p z * f z ∂μ)| ≤ B*(2*s) := by
  have cf := regularity pb lip
  have shift (t : Γ) (near : dist t 1 ≤ 2*s) (i : I) :
      |f (p i) - f (t*p i)| ≤ B*(2*s) := by
    have d : dist (p i) (t*p i) ≤ 2*s := by
      simpa only [one_mul,dist_comm 1 t] using (Bi.right (p i) 1 t).le.trans
        ((dist_comm 1 t).le.trans near)
    exact (lip _ _).trans (mul_le_mul_of_nonneg_left d pb)
  have hi := Cascade.compare q p (μ := μ) ps cf (fun t ht =>
    hq.mean_le (fun i _ => (abs_le.mp (shift t ht i)).2))
  have lo := Cascade.compare q p (μ := μ) ps (f := fun x => -f x) cf.neg (η := B*(2*s))
    (fun t ht => hq.mean_le (fun i _ => by
      unfold diff;linarith only [(abs_le.mp (shift t ht i)).1]))
  simp only [mean,mul_neg,Finset.sum_neg_distrib,integral_neg] at lo
  rw [abs_le]
  exact ⟨by unfold mean;linarith only [lo],hi⟩
end Cascade
end CutOverlaps.Dictionary.MetricCode
end

/-! The uniform bound for densities gives the signed Lipschitz test at every greater length. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open InnerProductSpace Regular Offer Cone Sieve
namespace Cascade

universe u v
variable {Γ : Type v} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ} {m l n k : ℕ}
    {I : Type u} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ}
    {D η ε M : ℝ}

open Pool
variable {b : ℝ}

theorem Uniform.expect (h : Uniform.{u,v} μ M r n s ε)
    (ps : 0 < s) (pb : 0 ≤ B) (pe : 0 ≤ ε) (le : n ≤ k)
    (q : Fin k → I → ℝ) (p : Fin k → I → Γ) (ok : ∀ i, Wide μ M r (q i) (p i))
    (size : (∫ x, |f x| ∂μ) ≤ 1) (lip : ∀ x y, |f x - f y| ≤ B * dist x y) :
    |mean (Offer.product q) (fun w => f (Pool.read p w)) - ∫ x, f x ∂μ| ≤ B*(2*s)+ε := by
  have hq := product_law (fun i => (ok i).prob)
  have c : Continuous (broad μ s (Offer.product q) (Pool.read p)) :=
    mean_cont _ (fun i => (double_density _ _ _).cont)
  have hi := integral_error (regularity pb lip) c size pe (h.longer le I q p ok)
  exact (abs_sub_le _ _ _).trans
    (add_le_add (cone_error (μ := μ) hq (Pool.read p) ps pb lip) hi)
end Cascade
end CutOverlaps.Dictionary.MetricCode
end

/-! Mixing against L¹-bounded tests of arbitrary polynomial Lipschitz growth. The threshold for the scale is chosen before the error. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open InnerProductSpace Regular Offer Cone Sieve
namespace Cascade

universe u v
variable {Γ : Type v} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ} {m l n k : ℕ}
    {I : Type u} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ}
    {D η ε M : ℝ}

open Pool
variable {b : ℝ}

variable [PreconnectedSpace Γ]

theorem estimate (ratios : Ratios μ)
    (speed : ∃ (C : ℝ) (e : ℕ), 0 < C ∧ ∀ m, Covar.Speeds Γ m (C*((m:ℝ)+1)^e))
    (M C : ℝ) (D : ℕ) (hm : 1 ≤ M) (hc : 0 < C) : Estimate μ M C D := by
  obtain ⟨d,m,h⟩ := gains ratios speed
  have input : Sieve.Input μ := by
    refine ⟨ratios, fun k => ?_⟩
    obtain ⟨K,e,pk,v⟩ := speed
    exact ⟨_,by positivity,v k⟩
  obtain ⟨a,pa,n,base⟩ := first.{v,v} hm input
  refine ⟨max 1 (max (1/a) (((2:ℝ)^d)^m)),le_max_left _ _,?_⟩
  intro η pe
  obtain ⟨l,ok⟩ := Gains.output.{v,v} h n D hc (half_pos pe) M
  refine ⟨l,?_⟩
  intro R big k le I inst q p prob guard F size lip
  obtain ⟨one,b⟩ := max_le_iff.mp big
  obtain ⟨l₀,dy⟩ := max_le_iff.mp b
  have pr := zero_lt_one.trans_le one
  have lo : 0 < 1/(8*R) := by positivity
  have hi : 1/(8*R) ≤ 1/R := one_div_le_one_div_of_le pr (by linarith only [pr])
  have top : 1/R ≤ a := by rw [div_le_iff₀ pr,mul_comm];exact (div_le_iff₀ pa).mp l₀
  have small := base _ lo (hi.trans top)
  obtain ⟨t,pt,price,flat⟩ := ok R dy _ _ (by positivity)
    ((mul_le_of_le_one_left lo.le (by norm_num : (1:ℝ)/4 ≤ 1)).trans hi) small
  apply (flat.expect pt (by positivity : 0 ≤ C*R^D) (half_pos pe).le le q p
    (fun i => ⟨prob i,guard i⟩) size lip).trans
  linarith only [price]
end Cascade
end CutOverlaps.Dictionary.MetricCode
end

/-! The compact rotation group input needs no numerical control of its Lie dimension. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open InnerProductSpace Regular Offer Cone Sieve
namespace Cascade

universe u v
variable {Γ : Type v} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ} {m l n k : ℕ}
    {I : Type u} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ}
    {D η ε M : ℝ}

open Pool
variable {b : ℝ}

open Orbit CompactTurn

theorem derived_estimate {K : Type*} [Fintype K] (G : Subgroup (Turn K))
    [MeasurableSpace (derived G)] [BorelSpace (derived G)]
    (μ : Measure (derived G)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (M C : ℝ) (D : ℕ) (hm : 1 ≤ M) (hc : 0 < C) : Estimate μ M C D := by
  letI : CompactSpace (derived G) :=
    isCompact_iff_compactSpace.mp (derived_closed _).isCompact
  letI : PreconnectedSpace (derived G) :=
    isPreconnected_iff_preconnectedSpace.mp (derived_connected _)
  exact estimate (Cone.ratios (derived G) μ) (Covar.polynomial_speeds G) M C D hm hc
end Cascade
end CutOverlaps.Dictionary.MetricCode
end
