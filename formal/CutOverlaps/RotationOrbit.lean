import CutOverlaps.RotationArc

/-! A quantitative first-order orbit hypothesis. Only displacements
on the visible moving subspace matter. The coefficient need not
have a uniform lower bound at fixed vectors. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Orbit
open Windows Book
variable {K : Type*} [Fintype K] {j h w R m : ℕ} {V F : Plane K}
    {u : Mode K} {z θ e : Space K} {a b C ε : ℝ}

abbrev Turn (K : Type*) [Fintype K] := Space K ≃ₗᵢ[ℝ] Space K
def active (F : Plane K) (θ : Space K) := θ - perpendicular F θ

def tangent (V F : Plane K) (M : Set (Turn K)) :=
  ∀ D : ℝ, 0 < D → ∃ b : ℝ, 0 < b ∧ ∃ C : ℝ, 0 < C ∧
  ∀ θ ∈ Vᗮ, ‖θ‖ ≤ D → 0 < ‖active F θ‖ →
    ∃ v : Space K, b*‖active F θ‖ ≤ ‖v‖ ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∃ U ∈ M, dist (θ+t • v) (U θ) ≤ C*(t*t)

def ray (M : Set (Turn K)) (θ e : Space K) (k C : ℝ) :=
  ‖e‖ = 1 ∧ ∀ τ ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc 0 (k*τ),
    ∃ U ∈ M, dist (θ+x • e) (U θ) ≤ C*(τ*τ)

variable {M : Set (Turn K)}

theorem tangent.rays (t : tangent V F M) {D : ℝ} (pd : 0 < D) :
    ∃ b : ℝ, 0 < b ∧ ∃ C : ℝ, 0 < C ∧
    ∀ θ ∈ Vᗮ, ‖θ‖ ≤ D → 0 < ‖active F θ‖ →
      ∃ e : Space K, ray M θ e (b*‖active F θ‖) C := by
  obtain ⟨b,pb,C,pc,h⟩ := t D pd
  refine ⟨b,pb,C,pc,fun θ hv le nz => ?_⟩
  obtain ⟨v,big,along⟩ := h θ hv le nz
  have pv := (mul_pos pb nz).trans_le big
  refine ⟨‖v‖⁻¹ • v,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr pv).le,inv_mul_cancel₀ pv.ne']
  intro τ ht x hx
  have hi : x/‖v‖ ≤ τ := by
    rw [div_le_iff₀ pv,mul_comm]
    exact hx.2.trans (mul_le_mul_of_nonneg_right big ht.1)
  have lo := div_nonneg hx.1 pv.le
  obtain ⟨U,hu,near⟩ := along _ ⟨lo,hi.trans ht.2⟩
  rw [div_eq_mul_inv,mul_smul] at near
  exact ⟨U,hu,near.trans (mul_le_mul_of_nonneg_left (mul_self_le_mul_self lo hi) pc.le)⟩


end Orbit
end CutOverlaps.Dictionary.MetricCode
end

/-! A turn followed by a positive scale changes all distances by
the same factor. Its image of the tangent direction is the kernel
for the transverse estimate. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Orbit
open Windows Book
variable {K : Type*} [Fintype K] {j h w R m : ℕ} {V F : Plane K}
    {u : Mode K} {z θ e : Space K} {a b C ε : ℝ}

def placed (Q : Turn K) (a : ℝ) (x : Space K) := a • Q x

theorem placed_dist (Q : Turn K) (pa : 0 ≤ a) (x y : Space K) :
    dist (placed Q a x) (placed Q a y) = a*dist x y := by
  rw [placed,placed,dist_eq_norm,←smul_sub,←map_sub,norm_smul,
    Real.norm_of_nonneg pa,Q.norm_map,dist_eq_norm]

def direction (Q : Turn K) (he : ‖e‖ = 1) : Mode K := ⟨Q e,Or.inr ((Q.norm_map e).trans he)⟩

theorem direction_ne (Q : Turn K) (he : ‖e‖ = 1) : (direction Q he).val ≠ 0 := by
  have h : ‖(direction Q he).val‖ = 1 := (Q.norm_map e).trans he
  exact norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)

theorem direction_line (Q : Turn K) (he : ‖e‖ = 1) (x : Space K) (t a : ℝ) :
    Packet.view (direction Q he) (placed Q a (x+t • e)) =
      Packet.view (direction Q he) (placed Q a x) := by
  have unit : ⟪Q e,Q e⟫ = 1 := by rw [real_inner_self_eq_norm_sq,Q.norm_map,he,one_pow]
  unfold placed
  rw [map_add,map_smul,smul_add,Arc.view_add,add_eq_left]
  change project (Q e) _ = 0
  rw [project,real_inner_smul_right,real_inner_smul_right,unit,mul_one,mul_smul,sub_self]

theorem line_dist (he : ‖e‖ = 1) (x : Space K) (s t : ℝ) :
    dist (x+s • e) (x+t • e) = |s-t| := by
  rw [dist_add_left,dist_eq_norm,←sub_smul,norm_smul,he,mul_one,Real.norm_eq_abs]


end Orbit
end CutOverlaps.Dictionary.MetricCode
end

/-! Sample a tangent line at the fine physical resolution.
The number of probes has the same exponential order as the
ratio of the middle and fine meshes. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Orbit
open Windows Book
variable {K : Type*} [Fintype K] {j h w R m : ℕ} {V F : Plane K}
    {u : Mode K} {z θ e : Space K} {a b C ε : ℝ}

def steps (ε : ℝ) (h : ℕ) := ⌈(tolerance ((1-ε)*h))⁻¹⌉₊

def offset (a : ℝ) (h i : ℕ) := i*(a*period (h+h))

theorem mesh (j h : ℕ) : period (j+h) = period j * period h := by
  unfold period
  rw [Nat.cast_add,Grid.tolerance_add]

theorem small (h : ℕ) : period h ≤ 1 := by
  have h₀ := Book.smaller 0 h
  simpa only [Nat.zero_add,period,Nat.cast_zero,tolerance,neg_zero,Real.rpow_zero] using h₀

theorem length (ε : ℝ) (h : ℕ) : 1 ≤ steps ε h * tolerance ((1-ε)*h) := by
  rw [←div_le_iff₀ (tolerance_pos _),one_div]
  exact Nat.le_ceil _

theorem range (pa : 0 < a) (ε : ℝ) (h : ℕ) (i : Fin (steps ε h)) :
    0 ≤ offset a h i ∧ offset a h i ≤ a*tolerance (ε*h)*period h := by
  have le := (Nat.lt_ceil.mp i.isLt)
  have eq : period (h+h) = tolerance ((1-ε)*h)*tolerance (ε*h)*period h := by
    rw [mesh,←Grid.tolerance_add,show (1-ε)*h+ε*h = h by ring]
    rfl
  rw [offset]
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (mul_pos pa (period_pos _)).le,?_⟩
  rw [←one_div] at le
  have prod := (lt_div_iff₀ (tolerance_pos _)).mp le
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_right prod.le
    (mul_pos (mul_pos pa (tolerance_pos (ε*h))) (period_pos h)).le]

theorem spaced (pa : 0 < a) (h : ℕ) {i l : Fin m} (ne : i ≠ l) :
    a*period (h+h) ≤ |offset a h i - offset a h l| := by
  rw [offset,offset,←sub_mul,abs_mul,abs_of_pos (mul_pos pa (period_pos _))]
  have le : (1:ℝ) ≤ |(i.val:ℝ)-l.val| := by
    rcases lt_or_gt_of_ne ne with hi|hi
    · have hl : (i.val:ℝ)+1 ≤ l.val := by exact_mod_cast hi
      exact le_trans (by linarith only [hl]) (neg_le_abs _)
    have hl : (l.val:ℝ)+1 ≤ i.val := by exact_mod_cast hi
    exact le_trans (by linarith only [hl]) (le_abs_self _)
  exact le_mul_of_one_le_left (mul_pos pa (period_pos _)).le le


end Orbit
end CutOverlaps.Dictionary.MetricCode
end

/-! All samples are chosen in the unrotated coordinates, before
the intervening word and its scale are revealed. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Orbit
open Windows Book
variable {K : Type*} [Fintype K] {j h w R m : ℕ} {V F : Plane K}
    {u : Mode K} {z θ e : Space K} {a b C ε : ℝ}
variable {M : Set (Turn K)} {D : ℝ}

structure Sample (M : Set (Turn K)) (θ e : Space K) (h : ℕ) (ε a C : ℝ)
    (U : Fin (steps ε h) → Turn K) : Prop where
  unit : ‖e‖ = 1
  allowed : ∀ i, U i ∈ M
  short : ∀ i : Fin (steps ε h), offset a h i ∈ Icc 0 (period h)
  near : ∀ i : Fin (steps ε h), dist (θ+(offset a h i) • e) (U i θ) ≤ C*period (h+h)

theorem sample (input : tangent V F M) (pd : 0 < D) (pe : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → ∀ᶠ h : ℕ in atTop, ∀ θ ∈ Vᗮ, ‖θ‖ ≤ D →
      tolerance (ε/2*h) ≤ ‖active F θ‖ →
      ∃ e : Space K, ∃ U, Sample M θ e h ε a C U := by
  obtain ⟨b,pb,C,pc,good⟩ := input.rays pd
  refine ⟨C,pc,fun a pa => ?_⟩
  filter_upwards [(Book.decay pe a).eventually_lt_const zero_lt_one,
    (Book.decay (half_pos pe) a).eventually_lt_const pb] with h small₁ small₂ θ hv le far
  obtain ⟨e,he,ray⟩ := good θ hv le ((tolerance_pos _).trans_le far)
  have enough : a*tolerance (ε*h) ≤ b*‖active F θ‖ := by
    have eq : tolerance (ε*h) = tolerance (ε/2*h) * tolerance (ε/2*h) := by
      rw [←Grid.tolerance_add,show ε/2*h+ε/2*h = ε*h by ring]
    rw [eq,←mul_assoc]
    exact mul_le_mul small₂.le far (tolerance_pos _).le pb.le
  have ok (i : Fin (steps ε h)) : offset a h i ∈ Icc 0 (b*‖active F θ‖*period h) :=
    ⟨(range pa ε h i).1,(range pa ε h i).2.trans
      (mul_le_mul_of_nonneg_right enough (period_pos _).le)⟩
  have close := fun i => ray (period h) ⟨(period_pos _).le,small h⟩ _ (ok i)
  choose U hu near using close
  refine ⟨e,U,he,hu,fun i => ?_,fun i => ?_⟩
  · exact ⟨(range pa ε h i).1,(range pa ε h i).2.trans
      (mul_le_of_le_one_left (period_pos _).le small₁.le)⟩
  rw [mesh]
  exact near i


end Orbit
end CutOverlaps.Dictionary.MetricCode
end

/-! Bounds on the length, transverse variation and separation of
the sampled arc, before its scale and orientation are changed. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Orbit
open Windows Book
variable {K : Type*} [Fintype K] {j h w R m : ℕ} {V F : Plane K}
    {u : Mode K} {z θ e : Space K} {a b C ε : ℝ}
variable {M : Set (Turn K)} {U : Fin (steps ε h) → Turn K}

def gap (C : ℝ) (w : ℕ) := 2*↑(w+2) + 2*C + 1

theorem gap_pos (pc : 0 < C) (w : ℕ) : 0 < gap C w := by unfold gap; positivity

variable (q : Sample M θ e h ε (gap C w) C U)
include q

theorem Sample.length (pc : 0 < C) (i : Fin (steps ε h)) :
    dist θ (U i θ) ≤ (1+C)*period h := by
  refine (dist_triangle _ (θ + offset (gap C w) h i • e) _).trans ?_
  rw [dist_comm θ,dist_self_add_left,norm_smul,q.unit,mul_one,Real.norm_of_nonneg (q.short i).1,
    add_mul,one_mul]
  exact add_le_add (q.short i).2 ((q.near i).trans
    (mul_le_mul_of_nonneg_left (smaller h h) pc.le))

theorem Sample.apart (pc : 0 < C) {i l : Fin (steps ε h)} (ne : i ≠ l) :
    2*↑(w+2)*period (h+h) < dist (U i θ) (U l θ) := by
  let x := θ + offset (gap C w) h i • e
  let y := θ + offset (gap C w) h l • e
  have lo : gap C w*period (h+h) ≤ dist x y := by
    rw [line_dist q.unit]
    exact spaced (gap_pos pc w) h ne
  have hi := dist_triangle4 x (U i θ) (U l θ) y
  rw [dist_comm (U l θ) y] at hi
  have lhs : dist x (U i θ) ≤ C*period (h+h) := q.near i
  have rhs : dist y (U l θ) ≤ C*period (h+h) := q.near l
  rw [gap] at lo
  linarith only [lo,hi,lhs,rhs,period_pos (h+h)]

theorem Sample.flat (Q : Turn K) (pa : 0 ≤ a) (i : Fin (steps ε h)) :
    dist (Packet.view (direction Q q.unit) (placed Q a θ))
      (Packet.view (direction Q q.unit) (placed Q a (U i θ))) ≤
      2*(a*(C*period (h+h))) := by
  rw [←direction_line Q q.unit θ (offset (gap C w) h i) a]
  apply (view_dist _ _ _).trans
  rw [placed_dist Q pa]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (q.near i) pa) (by norm_num)


end Orbit
end CutOverlaps.Dictionary.MetricCode
end

/-! Uniform control under all orthogonal coordinate changes
and a factor two of scale uncertainty. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Orbit
open Windows Book
variable {K : Type*} [Fintype K] {j h w R m : ℕ} {V F : Plane K}
    {u : Mode K} {z θ e : Space K} {a b C ε : ℝ}
variable {M : Set (Turn K)} {U : Fin (steps ε h) → Turn K}

def radius (C : ℝ) := ⌈2+4*C⌉₊

theorem family (q : Sample M θ e h ε (gap C w) C U) (pc : 0 < C)
    (Q : Turn K) (lo : period j ≤ a) (hi : a ≤ 2*period j) :
    Arc.Family j h w (radius C) (direction Q q.unit) (placed Q a θ)
      (fun i => placed Q a (U i θ)) := by
  have pa := (period_pos j).trans_le lo
  have r : 2+4*C ≤ radius C := Nat.le_ceil _
  refine ⟨direction_ne _ _,fun i => ?_,fun i => ?_,fun i l ne => ?_⟩
  · rw [placed_dist Q pa.le,mesh]
    refine (mul_le_mul hi (q.length pc i) dist_nonneg
      (mul_pos (by norm_num) (period_pos _)).le).trans ?_
    have le : 2*(1+C) ≤ radius C := by linarith only [pc,r]
    linarith only [mul_le_mul_of_nonneg_right le (mul_pos (period_pos j) (period_pos h)).le]
  · refine (q.flat Q pa.le i).trans ?_
    rw [Nat.add_assoc,mesh j (h+h)]
    have le : 4*C ≤ radius C := by linarith only [r]
    linarith only [mul_le_mul_of_nonneg_right hi (mul_pos pc (period_pos (h+h))).le,
      mul_le_mul_of_nonneg_right le (mul_pos (period_pos j) (period_pos (h+h))).le]
  rw [placed_dist Q pa.le,Nat.add_assoc,mesh j (h+h),mul_left_comm]
  exact (mul_lt_mul_of_pos_left (q.apart pc ne) (period_pos j)).trans_le
    (mul_le_mul_of_nonneg_right lo dist_nonneg)


end Orbit
end CutOverlaps.Dictionary.MetricCode
end

/-! Simultaneous orbital sampling. The exceptional event may depend
on the scale. The sampled rotations may depend on the test vector,
but not on the original rotation or the scale. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Orbit
open Windows Book
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
variable {T : Finset (Axis K)} {D ε γ B : ℝ} {M : Set (Turn K)}

def experiment (T : Finset (Axis K)) (V F : Plane K) (M : Set (Turn K))
    (D ε γ B a : ℝ) (h w : ℕ) :=
  ∃ G : ℕ → Set (Path A), (∀ j : ℕ, MeasurableSet (G j) ∧ p.law.real (G j)ᶜ ≤ γ) ∧
    ∀ θ ∈ Vᗮ, ‖θ‖ ≤ B → tolerance (ε/2*h) ≤ ‖active F θ‖ →
      ∃ U : Fin (steps ε h) → Turn K, (∀ i, U i ∈ M) ∧
        ∀ (Q : Turn K) (j : ℕ) (l : ℝ), period j ≤ l → l ≤ 2*period j →
          (∑ i, p.law.real (G j ∩ shifted r norm p T j (h+h)
            (Arc.threshold D ε h) w (placed Q l (U i θ)))) ≤
            steps ε h * tolerance (a*h)

theorem experiments (input : tangent V F M) (data : Arc.Lists r norm p T D ε)
    (pb : 0 < B) (pe : 0 < ε) (pg : 0 < γ) :
    ∃ b : ℕ, 0 < b ∧ ∀ w : ℕ, ∃ a : ℝ, 0 < a ∧ ∀ᶠ N : ℕ in atTop,
      experiment r norm p T V F M D ε γ B a (b*N) w := by
  obtain ⟨C,pc,choose⟩ := sample input pb pe
  obtain ⟨b,live,test⟩ := data.sampled γ pg
  refine ⟨b,live,fun w => ?_⟩
  obtain ⟨a,pa,good⟩ := test w (radius C)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (choose _ (gap_pos pc w))
  refine ⟨a,pa,?_⟩
  filter_upwards [eventually_ge_atTop n,good] with N large ready
  unfold Arc.Test at ready
  choose G fixed low use using ready
  refine ⟨G,fun j => ⟨(fixed j).meas,low j⟩,fun θ hθ bound far => ?_⟩
  obtain ⟨e,U,q⟩ := hn (b*N) (large.trans (Nat.le_mul_of_pos_left N live)) θ hθ bound far
  refine ⟨U,q.allowed,fun Q j l lo hi => ?_⟩
  exact use j _ (length _ _) _ _ _ (family q pc Q lo hi)


end Orbit
end CutOverlaps.Dictionary.MetricCode
end
