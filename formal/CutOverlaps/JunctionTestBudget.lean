import CutOverlaps.RotationAnnulus
import CutOverlaps.RotationMoving

/-! Finite-law moving entropy bound with all coefficients explicit.
The geometric price multiplies a sum over unordered times only once.
No tail, moment, or conditional independence hypothesis on the tree
is needed beyond the displayed packet and charge data. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells Step
namespace Rare

namespace Tree
variable {Ω : Type*} [MeasurableSpace Ω] {b : ℕ} (t : Tree Ω b)
    (μ : Measure Ω) [IsFiniteMeasure μ] {B D E : Set Ω}
open Components

variable {W O : Cells Ω} {I : Finset ℕ} {d M : ℕ} {κ r R : ℝ}
    {K : ℕ → Ω × Ω → ℝ}

theorem moving_entropy (plan : t.Schedule μ W O I d M κ r R K) (last : W.refines (t.R d)) :
    t.costAt μ I ≤ 32 * cmi μ W O (t.R 0) + t.expense μ I d M κ r R K := by
  have nest : ∀ i < d, (t.R (i+1)).refines (t.R i) := fun i _ => t.nest i
  have paid := tree_price μ O t.R d nest last _ (t.step_fee μ plan)
  have priced := paid.trans (add_le_add_right (t.total_fee μ plan) _)
  have split : entropy μ univ (t.R d) (t.R 0) =
      t.costAt μ (Finset.range d \ I) + t.costAt μ I := by
    rw [←tree_cost μ t.R d nest,costAt,costAt,Finset.sum_sdiff plan.selected]
  rw [split] at priced
  linarith only [priced]

theorem sim_rare (plan : t.Schedule μ W O I d M κ r R K) (last : W.refines (t.R d))
    (rare : (I.card:ℝ) * tolerance (R/2) ≤ 1) :
    t.costAt μ I ≤ 32 * cmi μ W O (t.R 0) +
      weight b M κ r * (t.costAt μ (Finset.range d \ I) + 2 * t.price μ I K) +
      b * (2 / Real.log 2) * μ.real univ + (Real.log 2)⁻¹ * b * t.price μ I K := by
  have priced := t.moving_entropy μ plan last
  have charge : (b:ℝ) * (2 / Real.log 2) * ((I.card:ℝ) * tolerance (R/2)) * μ.real univ ≤
      b * (2 / Real.log 2) * μ.real univ :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by norm_num) log_two_pos.le)) rare)
      measureReal_nonneg
  unfold expense at priced
  linarith only [priced,charge]

end Tree

end Rare
end CutOverlaps.Dictionary.MetricCode
end

/-! Geometry and testing inputs on an arbitrary sample space.
The moving coordinates need not be read as products on a shift.
All size estimates concern the actual finite partitions. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Components Rare Mesh Weave Cells

variable {Ω J T : Type*} [MeasurableSpace Ω]
variable {W O R P Q : Cells Ω} {Y : J → Ω → ℝ} {X : T → Ω → ℝ}
variable {k n m b C d offset M r ℓ : ℕ} {κ low Z H : ℝ}

def sparse (Y : J → Ω → ℝ) (n C d : ℕ) :=
  ∀ S : Finset ℕ, (∀ j ∈ S, ∃ x y i,
    Levels.Visible ((6*C+2)*(n+1)) j |Y i x - Y i y|) → S.card ≤ (n+3)^d

def floorMass (μ : Measure Ω) (W : Cells Ω) (m : ℕ) :=
  ∀ x, 0 < μ.real (W.atPoint x) → 1 ≤ (2:ℝ)^m * μ.real (W.atPoint x)

def far (Y : J → Ω → ℝ) (j : ℕ) (a : ℝ) (x y : Ω) :=
  ∃ i, tolerance ((a+a)+(a+a)) < 4^j * |Y i x - Y i y|

def localTests (μ : Measure Ω) (W O R : Cells Ω)
    (Y : J → Ω → ℝ) (X : T → Ω → ℝ) (n d offset M : ℕ) (κ low : ℝ) :=
  ∀ j ≥ offset, ∀ L : ℕ, Even L → M * low < L → L ≤ Levels.window d M n →
    ∀ D : Set Ω, cluster R Y X j D → 0 < μ.real D →
      packets μ W O D (κ * L)
        (fun x y => y ∈ D ∧ close Y X (j+L/2) x y)
        (far Y j (κ * L))

end CutOverlaps.History.Junction.Ledger
end

/-! Null word atoms never force a test. Select a moving
split only when two different children have positive support. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Components Rare Mesh Weave Cells

variable {Ω J T : Type*} [MeasurableSpace Ω]
variable {W O R P Q : Cells Ω} {Y : J → Ω → ℝ} {X : T → Ω → ℝ}
variable {k n m b C d offset M r ℓ : ℕ} {κ low Z H : ℝ}

variable (μ : Measure Ω) [IsFiniteMeasure μ]

def active (W Q : Cells Ω) (D : Set Ω) :=
  ∃ x ∈ D, ∃ y ∈ D, Q.atPoint x ≠ Q.atPoint y ∧
    0 < μ.real (W.atPoint x) ∧ 0 < μ.real (W.atPoint y)

theorem inactive (h : Q.refines P)
    (quiet : ∀ D ∈ P.parts, ¬active μ W Q D) :
    entropy μ univ Q P = 0 := by
  rw [entropy,setIntegral_univ,←integral_zero (μ := μ) (G := ℝ)]
  refine integral_congr_ae ?_
  filter_upwards [Angles.live_ae μ W] with x hx
  have sub : P.atPoint x =ᵐ[μ] Q.atPoint x := by
    filter_upwards [Angles.live_ae μ W] with y hy
    apply propext
    refine ⟨fun mem => ?_,fun mem => h x mem⟩
    have same : Q.atPoint x = Q.atPoint y := by
      by_contra neq
      exact quiet _ (P.finite.mem_toFinset.mpr (mem_range_self _))
        ⟨x,P.mem x,y,mem,neq,hx,hy⟩
    rw [same]
    exact Q.mem y
  have e : μ.real (P.atPoint x) = μ.real (Q.atPoint x) := congrArg ENNReal.toReal (measure_congr sub)
  rw [score,Cells.pair_comm P,absorbed h,pointCost,pointCost,univ_inter,univ_inter,e,sub_self]

end CutOverlaps.History.Junction.Ledger
end

/-! A finite matrix alphabet can accommodate all lengths up to
a common cutoff by adding one identity symbol. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Components Rare Mesh Weave Cells

variable {Ω J T : Type*} [MeasurableSpace Ω]
variable {W O R P Q : Cells Ω} {Y : J → Ω → ℝ} {X : T → Ω → ℝ}
variable {k n m b C d offset M r ℓ : ℕ} {κ low Z H : ℝ}

variable {A K U V : Type*} {L : ℕ}

theorem block_product {G : Type*} [Monoid G] (f : A → G) (n : ℕ) (x : Path A) :
    ((List.ofFn (block 0 n x)).map f).prod = multiply f n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have last : block 0 (n+1) x (Fin.last n) = x n := by simp [block]
    rw [List.ofFn_succ',List.concat_eq_append,List.map_append,List.prod_append,
      List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,last,multiply,←ih]
    rfl

def augmented {G : Type*} [Monoid G] (f : A → G) : Option A → G
  | none => 1
  | some i => f i

theorem pad {G : Type*} [Monoid G] (f : A → G) (w : List A) (le : w.length ≤ m) :
    ∃ x : Path (Option A), multiply (augmented f) m x = (w.map f).prod := by
  let v := w.map some ++ List.replicate (m-w.length) none
  have e : v.length = m := by simp [v,le]
  refine ⟨extend v.get,?_⟩
  have r : multiply (augmented f) v.length (extend v.get) = (v.map (augmented f)).prod := by
    rw [←block_product,read_extend,List.ofFn_get]
  refine (congrArg (fun i => multiply (augmented f) i (extend v.get)) e.symm).trans (r.trans ?_)
  simp [v,List.map_map,show augmented f ∘ some = f from rfl,augmented]

theorem size_order {m : ℕ} (len : m ≤ L*(n+1)) :
    m+3 ≤ (n+3)^(L+2) := by
  have low : L+1 ≤ (n+3)^(L+1) :=
    (Nat.lt_two_pow_self (n := L+1)).le.trans (Nat.pow_le_pow_left (by omega) _)
  rw [show L+2 = L+1+1 from rfl,pow_succ]
  exact (show m+3 ≤ (L+1)*(n+3) by nlinarith).trans (Nat.mul_le_mul_right _ low)

end CutOverlaps.History.Junction.Ledger
end

/-! One inverse square-root price gives both the disagreement
charge and the charge for failure of packet separation. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Components Rare Mesh Weave Cells

variable {Ω J T : Type*} [MeasurableSpace Ω]
variable {W O R P Q : Cells Ω} {Y : J → Ω → ℝ} {X : T → Ω → ℝ}
variable {k n m b C d offset M r ℓ : ℕ} {κ low Z H : ℝ}

def split (Y : J → Ω → ℝ) (ℓ : ℕ) (Q : Cells Ω) (D : Set Ω) (fee : Ω × Ω → ℝ) :=
  ∀ x ∈ D, ∀ y ∈ D, Q.atPoint x ≠ Q.atPoint y →
    ∃ i, 4^ℓ * |Y i x - Y i y| ≤ 1 ∧ 1 ≤ 4^ℓ * |Y i x - Y i y| * fee (x,y)^2

variable {D : Set Ω} {fee : Ω × Ω → ℝ}

theorem split.pays (h : split Y ℓ Q D fee) (nn : ∀ p, 0 ≤ fee p) (a : ℝ) :
    Rare.pays Q D a (far Y ℓ a) fee := by
  intro x hx y hy diff near
  obtain ⟨i,_,low⟩ := h x hx y hy diff
  have bound : 4^ℓ * |Y i x - Y i y| ≤ tolerance ((a+a)+(a+a)) :=
    le_of_not_gt fun lt => near ⟨i,lt⟩
  rw [Grid.tolerance_add (a+a)] at bound
  have one := low.trans (mul_le_mul_of_nonneg_right bound (sq_nonneg _))
  have pos := mul_nonneg (tolerance_pos (a+a)).le (nn (x,y))
  nlinarith only [one,pos]

theorem split.detects (h : split Y ℓ Q D fee) (nn : ∀ p, 0 ≤ fee p) :
    Tree.detects Q D fee := by
  intro x hx y hy diff
  obtain ⟨i,high,low⟩ := h x hx y hy diff
  have one := low.trans (mul_le_of_le_one_left (sq_nonneg _) high)
  nlinarith only [one,nn (x,y)]

theorem split.appears (h : split Y ℓ Q D fee) (nn : ∀ p, 0 ≤ fee p)
    {x y : Ω} (hx : x ∈ D) (hy : y ∈ D) (diff : Q.atPoint x ≠ Q.atPoint y)
    (bound : fee (x,y) ≤ (2:ℝ)^m) (cap : 2*m ≤ b) :
    ∃ i, Levels.Visible b ℓ |Y i x - Y i y| := by
  obtain ⟨i,high,low⟩ := h x hx y hy diff
  refine ⟨i,?_,high⟩
  have u : fee (x,y)^2 ≤ (2:ℝ)^b := by
    apply (pow_le_pow_left₀ (nn _) bound 2).trans
    rw [←pow_mul,mul_comm m]
    exact pow_le_pow_right₀ (by norm_num) cap
  rw [mul_comm ((2:ℝ)^b)]
  exact low.trans (mul_le_mul_of_nonneg_left u (by positivity))

theorem split_mesh {μ : Measure Ω} [Fintype J] {g : Ω → ℝ}
    (h : Mesh.Valid μ W P Q (scaled Y ℓ) g fee)
    (size : fine Y P ℓ) (hd : D ∈ P.parts) : split Y ℓ Q D fee := by
  intro x hx y hy ne
  have inside : y ∈ P.atPoint x := by rw [P.eq_of_mem hd hx]; exact hy
  obtain ⟨i,charged⟩ := h.charged x y inside ne
  rw [Mesh.difference] at charged
  exact ⟨i,size x y inside i,charged⟩

end CutOverlaps.History.Junction.Ledger
end

/-! The untested steps have exactly the fixed-step cost.
The tested steps have distinct scale indices. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Components Rare Mesh Weave Cells

variable {Ω J T : Type*} [MeasurableSpace Ω]
variable {W O R P Q : Cells Ω} {Y : J → Ω → ℝ} {X : T → Ω → ℝ}
variable {k n m b C d offset M r ℓ : ℕ} {κ low Z H : ℝ}

variable (μ : Measure Ω) [IsFiniteMeasure μ] (W : Cells Ω) (t : Tree Ω b) (d : ℕ)

def cuts := (Finset.range (2*d)).filter fun i =>
  (∃ j < d, i = 2*j) ∧ ∃ D ∈ (t.R i).parts, active μ W (t.R (i+1)) D

omit [IsFiniteMeasure μ] in
theorem cuts_sub : cuts μ W t d ⊆ Finset.range (2*d) := Finset.filter_subset _ _

omit [IsFiniteMeasure μ] in
theorem cuts_spec {i : ℕ} (hi : i ∈ cuts μ W t d) :
    (∃ j < d, i = 2*j) ∧ ∃ D ∈ (t.R i).parts, active μ W (t.R (i+1)) D :=
  (Finset.mem_filter.mp hi).2

omit [IsFiniteMeasure μ] in
theorem index_injective (offset : ℕ) : Set.InjOn (index offset) (cuts μ W t d) := by
  intro i hi j hj eq
  obtain ⟨a,_,ea⟩ := (cuts_spec μ W t d hi).1
  obtain ⟨b,_,eb⟩ := (cuts_spec μ W t d hj).1
  unfold index at eq
  omega

omit [IsFiniteMeasure μ] in
theorem other_sub : oddSteps d ⊆ Finset.range (2*d) \ cuts μ W t d := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  have h := Finset.mem_range.mp hj
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩
  intro bad
  obtain ⟨a,_,ea⟩ := (cuts_spec μ W t d bad).1
  omega

theorem other_cost :
    t.costAt μ (Finset.range (2*d) \ cuts μ W t d) =
      ∑ j ∈ Finset.range d, entropy μ univ (t.R (2*j+1+1)) (t.R (2*j+1)) := by
  let f := fun i => entropy μ univ (t.R (i+1)) (t.R i)
  have no (i) (hi : i ∈ Finset.range (2*d) \ cuts μ W t d) (out : i ∉ oddSteps d) :
      f i = 0 := by
    obtain ⟨cap,missing⟩ := Finset.mem_sdiff.mp hi
    rcases Weave.split d (Finset.mem_range.mp cap) with even|⟨j,hj,rfl⟩
    · apply inactive μ (W := W) (t.nest i)
      exact fun D hd activeD => missing (Finset.mem_filter.mpr ⟨cap,even,D,hd,activeD⟩)
    exact (out (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩)).elim
  refine (Finset.sum_subset (f := f) (other_sub μ W t d) no).symm.trans ?_
  rw [oddSteps,Finset.sum_image]
  intro i _ j _ eq
  dsimp only at eq
  omega

end CutOverlaps.History.Junction.Ledger
end

/-! Polynomially many moving levels for arbitrary real matrix
products of lengths bounded linearly in n. Every coordinate is
permitted its own word, which is stronger than a common spelling. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Components Rare Mesh Weave Cells

variable {Ω J T : Type*} [MeasurableSpace Ω]
variable {W O R P Q : Cells Ω} {Y : J → Ω → ℝ} {X : T → Ω → ℝ}
variable {k n m b C d offset M r ℓ : ℕ} {κ low Z H : ℝ}

variable {A K U V : Type*} {L : ℕ}
variable [Fintype A] [Fintype K] [Fintype U] [DecidableEq K]

def degree (A K U : Type*) [Fintype A] [Fintype K] [Fintype U] (C L : ℕ) :=
  (L+3) * Levels.degree (6*C+2) (Fintype.card K)
    (Fintype.card (Levels.Symbols (Option A) K U))

omit [MeasurableSpace Ω] in
theorem matrix_sparse (F : A → Matrix K K ℝ) (B : Matrix U K ℝ)
    (showY : ∀ j, ∃ p q, ∀ x, ∃ w : List A, w.length ≤ L*(n+1) ∧
      Y j x = (B * (w.map F).prod) p q) :
    sparse Y n C (degree A K U C L) := by
  let m := (L+1)*(n+1)
  let h := (6*C+2)*(n+1)
  have up : h ≤ (6*C+2)*(m+1) := by unfold h m; gcongr; nlinarith
  have le : L*(n+1) ≤ m := Nat.mul_le_mul_right _ (Nat.le_succ _)
  intro S witness
  have read (ℓ) (hℓ : ℓ ∈ S) : Levels.Split (augmented F) B m h ℓ := by
    obtain ⟨x,y,j,e⟩ := witness _ hℓ
    obtain ⟨p,q,get⟩ := showY j
    obtain ⟨u,hu,eu⟩ := get x
    obtain ⟨v,hv,ev⟩ := get y
    obtain ⟨a,ha⟩ := pad F u (hu.trans le)
    obtain ⟨b,hb⟩ := pad F v (hv.trans le)
    refine ⟨a,b,p,q,?_⟩
    rw [ha,hb,←eu,←ev]
    exact e
  apply ((Levels.matrix_bound (augmented F) B S read).trans (Levels.polynomial up)).trans
  rw [degree,pow_mul]
  exact Nat.pow_le_pow_left (size_order (L := L+1) (n := n) le_rfl) _

end CutOverlaps.History.Junction.Ledger
end

/-! Both charges on the retained sample use the same
annular price. The copy term has a finite dictionary. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Components Rare Mesh Weave Cells

variable {Ω J T : Type*} [MeasurableSpace Ω]
variable {W O R P Q : Cells Ω} {Y : J → Ω → ℝ} {X : T → Ω → ℝ}
variable {k n m b C d offset M r ℓ : ℕ} {κ low Z H : ℝ}

variable [Fintype J] [Fintype T]
variable {w : ℕ → Ω → ℝ} (h : Weave.Data W R Y X offset w)
variable (μ : Measure Ω) [IsFiniteMeasure μ] (k r : ℕ)
local notation "𝓣" => h.tree μ k r
local notation "𝓘" => cuts μ W 𝓣 r

theorem fixed_cost {I : Type*} [Fintype I] (code : Copies.coded R X I) :
    k * (𝓣).costAt μ (Finset.range (2*r) \ 𝓘) ≤
      μ.real univ * ((Fintype.card I:ℝ) * (Real.log (k+1) / Real.log 2)) +
        Fixed.coefficient T k * Weave.budget μ w r := by
  rw [other_cost]
  refine le_of_eq_of_le ?_ (h.cost μ k code r)
  apply congrArg ((k:ℝ) * ·)
  exact Finset.sum_congr rfl fun i hi => by
    rw [h.later μ k r (Finset.mem_range.mp hi),h.mid μ k r (Finset.mem_range.mp hi)]

theorem positive_price {i : ℕ} (hi : i ∈ 𝓘) :
    (∀ p, 0 ≤ h.price μ k i p) ∧ Integrable (h.price μ k i) (μ.prod μ) := by
  obtain ⟨a,_,rfl⟩ := (cuts_spec μ W 𝓣 r hi).1
  exact ⟨(h.move μ k a).nonnegative,(h.move μ k a).integrable⟩

theorem moving_cost :
    (𝓣).price μ 𝓘 (h.price μ k) ≤ 256 * Fintype.card J * Weave.budget μ w r := by
  let S := (Finset.range r).image (fun j => 2*j)
  have sub : 𝓘 ⊆ S := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := (cuts_spec μ W 𝓣 r hi).1
    exact Finset.mem_image.mpr ⟨a,Finset.mem_range.mpr ha,rfl⟩
  let f := fun i => ∑ D ∈ ((𝓣).R i).parts, pairPrice μ (h.price μ k i) D
  have ok (i) (hi : i ∈ S) : 0 ≤ f i := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.sum_nonneg fun _ _ => pairPrice_nn μ (h.move μ k a).nonnegative _
  refine (Finset.sum_le_sum_of_subset_of_nonneg (f := f) sub (fun i hi _ => ok i hi)).trans ?_
  have inj : Set.InjOn (fun j : ℕ => 2*j) (Finset.range r) := by
    intro i _ j _ eq
    dsimp only at eq
    omega
  unfold S
  rw [Finset.sum_image inj,Weave.budget,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  unfold f
  rw [h.prior μ k r (Finset.mem_range.mp hi).le]
  exact (h.move μ k i).total

end CutOverlaps.History.Junction.Ledger
end

/-! Fixed right and left coordinate changes are allowed. The
last column is supplied by a single extra finite-alphabet letter. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Components Rare Mesh Weave Cells

variable {Ω J T : Type*} [MeasurableSpace Ω]
variable {W O R P Q : Cells Ω} {Y : J → Ω → ℝ} {X : T → Ω → ℝ}
variable {k n m b C d offset M r ℓ : ℕ} {κ low Z H : ℝ}

variable {A K U V : Type*} {L : ℕ}
variable [Fintype A] [Fintype K] [Fintype U] [Fintype V] [DecidableEq K]

def columns (F : A → Matrix K K ℝ) (D : Matrix K V ℝ) : A ⊕ V → Matrix K K ℝ
  | .inl a => F a
  | .inr q => Matrix.of fun i _ => D i q

omit [Fintype A] [Fintype V] [Fintype U] in
theorem project (F : A → Matrix K K ℝ) (B : Matrix U K ℝ) (D : Matrix K V ℝ)
    (w : List A) (p : U) (q : V) (c : K) :
    (B * ((w.map Sum.inl ++ [Sum.inr q]).map (columns F D)).prod) p c =
      (B * (w.map F).prod * D) p q := by
  rw [List.map_append,List.prod_append,List.map_map,
    show columns F D ∘ Sum.inl = F from rfl,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,←Matrix.mul_assoc,Matrix.mul_apply,Matrix.mul_apply]
  rfl

omit [MeasurableSpace Ω] in
theorem sandwich_sparse [Nonempty K] (F : A → Matrix K K ℝ)
    (B : Matrix U K ℝ) (D : Matrix K V ℝ)
    (showY : ∀ j, ∃ p q, ∀ x, ∃ w : List A, w.length ≤ L*(n+1) ∧
      Y j x = (B * (w.map F).prod * D) p q) :
    sparse Y n C (degree (A ⊕ V) K U C (L+1)) := by
  apply matrix_sparse (columns F D) B
  intro j
  obtain ⟨p,q,read⟩ := showY j
  let c := Classical.arbitrary K
  refine ⟨p,c,?_⟩
  intro x
  obtain ⟨w,le,e⟩ := read x
  refine ⟨w.map Sum.inl ++ [Sum.inr q],?_,e.trans (project F B D w p q c).symm⟩
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
  nlinarith

end CutOverlaps.History.Junction.Ledger
end

/-! The explicit finite-size bill, before the local packet
test is supplied. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Components Rare Mesh Weave Cells

variable {Ω J T : Type*} [MeasurableSpace Ω]
variable {W O R P Q : Cells Ω} {Y : J → Ω → ℝ} {X : T → Ω → ℝ}
variable {k n m b C d offset M r ℓ : ℕ} {κ low Z H : ℝ}

variable [Fintype J] [Fintype T]
variable {w : ℕ → Ω → ℝ} (h : Weave.Data W R Y X offset w)
variable (μ : Measure Ω) [IsFiniteMeasure μ] (k r : ℕ)
local notation "𝓣" => h.tree μ k r
local notation "𝓘" => cuts μ W 𝓣 r

theorem fixed_bound {I : Type*} [Fintype I] (code : Copies.coded R X I)
    (pos : 0 < k) (small : μ.real univ ≤ 1) (cap : Weave.budget μ w r ≤ Z) :
    (𝓣).costAt μ (Finset.range (2*r) \ 𝓘) ≤ fixedPart T k (Fintype.card I) Z := by
  rw [fixedPart,le_div_iff₀ (by exact_mod_cast pos : (0:ℝ) < k),mul_comm]
  refine (fixed_cost h μ k r code).trans (add_le_add ?_ ?_)
  · exact mul_le_of_le_one_left
      (mul_nonneg (Nat.cast_nonneg _) (dictionary_nn k)) small
  exact mul_le_mul_of_nonneg_left cap (by unfold Fixed.coefficient Fixed.factorK; positivity)

theorem moving_bound (cap : Weave.budget μ w r ≤ Z) :
    (𝓣).price μ 𝓘 (h.price μ k) ≤ priceFactor J * Z :=
  (moving_cost h μ k r).trans (mul_le_mul_of_nonneg_left cap (by positivity))

theorem bill_bound {I : Type*} [Fintype I] (code : Copies.coded R X I)
    (pos : 0 < k) (small : μ.real univ ≤ 1) (cap : Weave.budget μ w r ≤ Z)
    {M : ℕ} {κ low : ℝ} (hm : 0 < M) (hp : 0 < κ) (hr : 0 ≤ low) :
    let b := Weave.width J T
    (1 + Tree.weight b M κ low) * (𝓣).costAt μ (Finset.range (2*r) \ 𝓘) +
      (2 * Tree.weight b M κ low + (Real.log 2)⁻¹ * b) * (𝓣).price μ 𝓘 (h.price μ k) +
      b * (2 / Real.log 2) ≤ Weave.bill J T k M κ low (Fintype.card I) Z := by
  have weight := Tree.weight_nn (Weave.width J T) hm hp hr
  have log := log_two_pos
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (fixed_bound h μ k r code pos small cap) (by positivity))
    (mul_le_mul_of_nonneg_left (moving_bound h μ k r cap) (by positivity))) le_rfl

end CutOverlaps.History.Junction.Ledger
end

/-! Every active moving step has a visible coordinate gap.
A polynomial count of such gaps bounds the number of steps,
regardless of the depth of the full refinement. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Components Rare Mesh Weave Cells

variable {Ω J T : Type*} [MeasurableSpace Ω]
variable {W O R P Q : Cells Ω} {Y : J → Ω → ℝ} {X : T → Ω → ℝ}
variable {k n m b C d offset M r ℓ : ℕ} {κ low Z H : ℝ}

variable [Fintype J] [Fintype T]
variable {w : ℕ → Ω → ℝ} (h : Weave.Data W R Y X offset w)
variable (μ : Measure Ω) [IsFiniteMeasure μ] (k r : ℕ)
local notation "𝓣" => h.tree μ k r
local notation "𝓘" => cuts μ W 𝓣 r

theorem separating {i : ℕ} (hi : i ∈ 𝓘) (D : Set Ω)
    (hd : D ∈ ((𝓣).R i).parts) :
    split Y (Weave.index offset i) ((𝓣).R (i+1)) D (h.price μ k i) := by
  obtain ⟨j,hj,rfl⟩ := (cuts_spec μ W 𝓣 r hi).1
  rw [h.prior μ k r hj.le] at hd
  rw [h.mid μ k r hj,Weave.index,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact split_mesh (h.move μ k j) (h.stage μ k j).rangeY hd

theorem parent_cap (cap : (𝓣).price μ 𝓘 (h.price μ k) ≤ 2^m)
    {i : ℕ} (hi : i ∈ 𝓘) {D : Set Ω} (hd : D ∈ ((𝓣).R i).parts) :
    pairPrice μ (h.price μ k i) D ≤ 2^m := by
  have nn (j) (hj : j ∈ 𝓘) (B : Set Ω) : 0 ≤ pairPrice μ (h.price μ k j) B :=
    pairPrice_nn μ (positive_price h μ k r hj).1 B
  refine (Finset.single_le_sum (f := pairPrice μ (h.price μ k i))
    (fun B _ => nn i hi B) hd).trans ?_
  exact (Finset.single_le_sum (f := fun j => ∑ B ∈ ((𝓣).R j).parts,
      pairPrice μ (h.price μ k j) B)
    (fun j hj => Finset.sum_nonneg fun B _ => nn j hj B) hi).trans cap

theorem few (small : μ.real univ ≤ 1) (mass : floorMass μ W (C*(n+1)))
    (cap : (𝓣).price μ 𝓘 (h.price μ k) ≤ 2^(C*(n+1))) (poly : sparse Y n C d) :
    (𝓘).card ≤ (n+3)^d := by
  rw [←Finset.card_image_of_injOn (index_injective μ W 𝓣 r offset)]
  apply poly
  intro j hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨D,hd,x,hx,y,hy,diff,px,py⟩ := (cuts_spec μ W 𝓣 r hi).2
  let Q := (𝓣).R (i+1)
  have wq : W.refines Q := h.word μ k r _
  have sub (z : Ω) (hz : z ∈ D) : W.atPoint z ⊆ D := by
    rw [←((𝓣).R i).eq_of_mem hd hz]
    exact h.word μ k r _ z
  obtain ⟨nn,ok⟩ := positive_price h μ k r hi
  obtain ⟨u,hu,v,hv,bound⟩ := Levels.cheap_pair μ (W.meas x) (W.meas y)
    (sub x hx) (sub y hy) (mass x px) (mass y py)
    ((measureReal_mono (subset_univ _)).trans small) nn ok (parent_cap h μ k r cap hi hd)
  refine ⟨u,v,(separating h μ k r hi D hd).appears nn (sub _ hx hu) (sub _ hy hv) ?_ bound ?_⟩
  · rw [Q.stable (wq x hu),Q.stable (wq y hv)]
    exact diff
  nlinarith

end CutOverlaps.History.Junction.Ledger
end

/-! Packet tests in a common geometry give all the probes needed
by the actual selected tree. Descendants outside the constructed
depth are covered by padding. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Components Rare Mesh Weave Cells

variable {Ω J T : Type*} [MeasurableSpace Ω]
variable {W O R P Q : Cells Ω} {Y : J → Ω → ℝ} {X : T → Ω → ℝ}
variable {k n m b C d offset M r ℓ : ℕ} {κ low Z H : ℝ}

variable [Fintype J] [Fintype T]
variable {w : ℕ → Ω → ℝ} (h : Weave.Data W R Y X offset w)
variable (μ : Measure Ω) [IsFiniteMeasure μ] (k r : ℕ)
local notation "𝓣" => h.tree μ k r
local notation "𝓘" => cuts μ W 𝓣 r

theorem schedule (last : h.saturated μ k r)
    (pos : 0 < κ) (hm : 0 < M) (even : Even M) (many : 16 ≤ κ * M) (hr : 32 ≤ low)
    (test : localTests μ W O R Y X n d offset M κ low) :
    (𝓣).Schedule μ W O 𝓘 (2*r) M κ low (Levels.cutoff d n) (h.price μ k) := by
  refine ⟨pos,hm,many,hr,cuts_sub _ _ _ _,h.honest μ k r,h.constancy μ k r,
    fun _ hi => (positive_price h μ k r hi).1,fun _ hi => (positive_price h μ k r hi).2,
    fun _ hi D hd => (separating h μ k r hi D hd).detects (positive_price h μ k r hi).1,?_⟩
  intro i hi v high cap D hd live
  have length : (M:ℝ) * low < (M*v : ℕ) := by
    rw [Nat.cast_mul]
    exact mul_lt_mul_of_pos_left high (Nat.cast_pos.mpr hm)
  have small : ((M*v : ℕ):ℝ) ≤ Levels.window d M n := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr cap).trans (Levels.cutoff_size _ _))
      (Nat.cast_nonneg _)
  obtain ⟨j,_,rfl⟩ := (cuts_spec μ W 𝓣 r hi).1
  have ix : Weave.index offset (2*j) = offset+j := by unfold Weave.index; omega
  have box : cluster R Y X (offset+j) D := by
    intro x hx y hy
    have mem : y ∈ ((𝓣).R (2*j)).atPoint x := by
      rw [((𝓣).R (2*j)).eq_of_mem hd hx]
      exact hy
    obtain ⟨y1,y2⟩ := h.precision μ k r last j
    exact ⟨h.read_root μ k r _ _ mem,y1 x y mem,y2 x y mem⟩
  have fee := (separating h μ k r hi D hd).pays (positive_price h μ k r hi).1 (κ * (M*v:ℕ))
  rw [ix] at fee
  have e := even.mul_right v
  refine ⟨h.word μ k r _,_,_,?_,test _ (Nat.le_add_right _ _) _ e length small D box live,fee⟩
  intro x hx y hy
  have prev := (𝓣).deeper (2*j) (M*v) x hy
  rw [((𝓣).R (2*j)).eq_of_mem hd hx] at prev
  refine ⟨prev,?_⟩
  have eq : 2*j+M*v = 2*(j+(M*v)/2) := by obtain ⟨_,e⟩ := e; omega
  rw [eq] at hy
  rw [add_assoc]
  obtain ⟨y1,y2⟩ := h.precision μ k r last (j+(M*v)/2)
  exact ⟨y1 x y hy,y2 x y hy⟩

end CutOverlaps.History.Junction.Ledger
end

/-! Eliminate all moving and fixed charges at any saturated depth.
The same observation pays for every packet test. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Components Rare Mesh Weave Cells

variable {Ω J T : Type*} [MeasurableSpace Ω]
variable {W O R P Q : Cells Ω} {Y : J → Ω → ℝ} {X : T → Ω → ℝ}
variable {k n m b C d offset M r ℓ : ℕ} {κ low Z H : ℝ}

variable [Fintype J] [Fintype T]
variable {w : ℕ → Ω → ℝ} (h : Weave.Data W R Y X offset w)
variable (μ : Measure Ω) [IsFiniteMeasure μ] (k r : ℕ)
local notation "𝓣" => h.tree μ k r
local notation "𝓘" => cuts μ W 𝓣 r

theorem tree_bill {I : Type*} [Fintype I] (code : Copies.coded R X I)
    (last : h.saturated μ k r) (hk : 0 < k) (small : μ.real univ ≤ 1)
    (mass : floorMass μ W (C*(n+1))) (poly : sparse Y n C d)
    (cap : priceFactor J * Z ≤ 2^(C*(n+1))) (fees : Weave.budget μ w r ≤ Z)
    (pos : 0 < κ) (hm : 0 < M) (even : Even M) (many : 16 ≤ κ * M) (hr : 32 ≤ low)
    (test : localTests μ W O R Y X n d offset M κ low) :
    entropy μ univ ((𝓣).R (2*r)) R ≤ 32 * cmi μ W O R +
      Weave.bill J T k M κ low (Fintype.card I) Z := by
  have plan := schedule h μ k r last pos hm even many hr test
  have size := few h μ k r small mass ((moving_bound h μ k r fees).trans cap) poly
  have move := (𝓣).sim_rare μ plan (h.word μ k r _) (Levels.cutoff_tail size)
  rw [h.root] at move
  have pay := bill_bound h μ k r code hk small fees hm pos (by linarith only [hr])
  have split : entropy μ univ ((𝓣).R (2*r)) R =
      (𝓣).costAt μ (Finset.range (2*r) \ 𝓘) + (𝓣).costAt μ 𝓘 := by
    have nest : ∀ i < 2*r, ((𝓣).R (i+1)).refines ((𝓣).R i) := fun i _ => (𝓣).nest i
    have costs := tree_cost μ (𝓣).R (2*r) nest
    rw [h.root] at costs
    rw [←costs,Tree.costAt,Tree.costAt,
      Finset.sum_sdiff (cuts_sub μ W 𝓣 r)]
  have smallTail := mul_le_of_le_one_right
    (mul_nonneg (Nat.cast_nonneg (Weave.width J T)) (div_nonneg (by norm_num : (0:ℝ) ≤ 2) log_two_pos.le)) small
  rw [split]
  linarith only [pay,move,smallTail]

end CutOverlaps.History.Junction.Ledger
end

/-! A finite refinement bound directly on the retained sample.
The histories, thresholds, finite depth and tree are all constructed
inside the proof. No assumption on source or ambient alphabet
cardinality occurs in the estimate. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Components Rare Mesh Weave Cells

variable {Ω J T : Type*} [MeasurableSpace Ω]
variable {W O R P Q : Cells Ω} {Y : J → Ω → ℝ} {X : T → Ω → ℝ}
variable {k n m b C d offset M r ℓ : ℕ} {κ low Z H : ℝ}

variable (μ : Measure Ω) [IsFiniteMeasure μ]

theorem report_le (R : Cells Ω) (reads : P.refines Q) :
    entropy μ univ Q R ≤ entropy μ univ P R := by
  have a : entropy μ univ Q (R.pair P) = 0 := by
    simp only [entropy,score,absorbed ((R.snd P).trans reads),sub_self,integral_zero]
  linarith only [balance μ univ Q R P,a,entropy_nonneg μ MeasurableSet.univ P (R.pair Q)]

theorem charge_root (P Q R : Cells Ω) :
    entropy μ univ Q P ≤ entropy μ univ R P + entropy μ univ Q R := by
  linarith only [balance μ univ Q P R,entropy_nonneg μ MeasurableSet.univ R (P.pair Q),
    entropy_mono μ MeasurableSet.univ Q (P.snd R)]

variable [Fintype J] [Fintype T]

theorem trial {I : Type*} [Fintype I] {B : ℕ → Set Ω}
    (start : W.refines R) (move : ∀ j, W.Known (Y j)) (fix : ∀ t, W.Known (X t))
    (my : fine Y R offset) (mx : fine X R offset)
    (ev : Annulus.events W B) (hit : Annulus.retained μ W R Y X offset B)
    (price : Annulus.expense μ B H) (code : Copies.coded R X I)
    (hk : 0 < k) (small : μ.real univ ≤ 1)
    (mass : floorMass μ W (C*(n+1))) (poly : sparse Y n C d)
    (cap : priceFactor J * (2*H) ≤ 2^(C*(n+1)))
    (pos : 0 < κ) (hm : 0 < M) (even : Even M) (many : 16 ≤ κ * M) (hr : 32 ≤ low)
    (test : localTests μ W O R Y X n d offset M κ low)
    (decode : ∀ x, ∀ y ∈ R.atPoint x,
      (∀ j, Y j y = Y j x) → (∀ t, X t y = X t x) → y ∈ Q.atPoint x) :
    entropy μ univ Q R ≤ 32 * cmi μ W O R +
      Weave.bill J T k M κ low (Fintype.card I) (2*H) := by
  obtain ⟨w,h,fees⟩ := Annulus.build μ start move fix my mx ev hit price
  obtain ⟨r,last⟩ := (h.saturates μ k).exists
  apply (report_le μ R (h.resolves μ k r last decode)).trans
  exact tree_bill h μ k r code last hk small mass poly cap (fees r) pos hm even many hr test

end CutOverlaps.History.Junction.Ledger
end

/-! Choose a copy count and annular tolerance before the sample,
observation, and scale offset have been selected. For every later
length, the tolerance buys the prescribed aggregate error. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Components Rare Mesh Weave Cells

variable {Ω J T : Type*} [MeasurableSpace Ω]
variable {W O R P Q : Cells Ω} {Y : J → Ω → ℝ} {X : T → Ω → ℝ}
variable {k n m b C d offset M r ℓ : ℕ} {κ low Z H : ℝ}

theorem refinement (J T : Type*) [Fintype J] [Fintype T] (L : ℝ)
    {ε : ℝ} (pe : 0 < ε) (hc : 0 < C)
    (pos : 0 < κ) (hm : 0 < M) (even : Even M) (many : 16 ≤ κ * M) (hr : 32 ≤ low) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
        {μ : Measure Ω} [IsFiniteMeasure μ] {W O R Q : Cells Ω}
        {Y : J → Ω → ℝ} {X : T → Ω → ℝ} {offset d : ℕ} {B : ℕ → Set Ω} {H : ℝ},
      W.refines R → (∀ j, W.Known (Y j)) → (∀ t, W.Known (X t)) →
      fine Y R offset → fine X R offset →
      Annulus.events W B → Annulus.retained μ W R Y X offset B →
      Annulus.expense μ B H → Copies.coded R X I →
      (Fintype.card I:ℝ) ≤ L*n → H ≤ δ*n → μ.real univ ≤ 1 →
      floorMass μ W (C*(n+1)) → sparse Y n C d →
      localTests μ W O R Y X n d offset M κ low →
      (∀ x, ∀ y ∈ R.atPoint x,
        (∀ j, Y j y = Y j x) → (∀ t, X t y = X t x) → y ∈ Q.atPoint x) →
      entropy μ univ Q (blank Ω) ≤ entropy μ univ R (blank Ω) + 32 * cmi μ W O R + ε*n := by
  obtain ⟨k,hk,δ,hd,ok⟩ := Annulus.selection J T L pe hc hm pos (by linarith only [hr] : 0 ≤ low)
  refine ⟨δ,hd,?_⟩
  filter_upwards [ok] with n hn
  intro Ω I _ _ μ _ W O R Q Y X offset d B H start move fix my mx ev hit price code
    size cost small mass poly test decode
  obtain ⟨cap,pay⟩ := hn _ _ size cost
  have estimate := trial μ start move fix my mx ev hit price code hk small mass poly cap
    pos hm even many hr test decode
  rw [add_assoc]
  exact (charge_root μ (blank Ω) Q R).trans (add_le_add le_rfl
    (estimate.trans (add_le_add le_rfl pay)))

end CutOverlaps.History.Junction.Ledger
end
