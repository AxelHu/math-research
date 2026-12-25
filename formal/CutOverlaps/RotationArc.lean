import CutOverlaps.RotationBook

/-! Discrete short arcs of translations at the two physical scales.
No compact-group structure is needed for this estimate. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Arc
open Windows Book
variable {J K : Type*} [Fintype K] {j h w R : ℕ} {u : Mode K} {z : Space K}
    {v : J → Space K} {x y a : Space K}

structure Family (j h w R : ℕ) (u : Mode K) (z : Space K) (v : J → Space K) : Prop where
  direction : u.val ≠ 0
  short : ∀ i, dist z (v i) ≤ R*period (j+h)
  flat : ∀ i, dist (Packet.view u z) (Packet.view u (v i)) ≤ R*period (j+h+h)
  split : ∀ i l, i ≠ l → 2*↑(w+2)*period (j+h+h) < dist (v i) (v l)

theorem view_add (u : Mode K) (x y : Space K) :
    Packet.view u (x+y) = Packet.view u x + Packet.view u y := by
  simp only [Packet.view,project,inner_add_right,add_smul]
  abel

theorem view_sub (u : Mode K) (x y : Space K) :
    Packet.view u (x-y) = Packet.view u x - Packet.view u y := by
  simp only [Packet.view,project,inner_sub_right,sub_smul]
  abel

variable (q : Family j h w R u z v)

include q

theorem Family.near (i : J) (hit : dist a (x+v i) ≤ ↑(w+2)*period (j+h+h)) :
    dist (a-z) x ≤ ↑(R+(w+2))*period (j+h) := by
  rw [undo,Nat.cast_add,add_comm (R:ℝ),add_mul]
  refine (dist_triangle _ (x+v i) _).trans (add_le_add
    (hit.trans (mul_le_mul_of_nonneg_left (smaller (j+h) h) (Nat.cast_nonneg _))) ?_)
  rw [dist_add_left,dist_comm]
  exact q.short i

theorem Family.transverse (i : J) (hit : dist a (x+v i) ≤ ↑(w+2)*period (j+h+h)) :
    dist (Packet.view u (a-z)) (Packet.view u x) ≤ ↑(R+2*(w+2))*period (j+h+h) := by
  rw [view_sub,undo,Nat.cast_add,add_comm (R:ℝ),add_mul,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  have hv := (view_dist u a _).trans (mul_le_mul_of_nonneg_left hit (by norm_num))
  rw [view_add] at hv
  refine (dist_triangle _ _ _).trans (add_le_add hv ?_)
  rw [dist_add_left,dist_comm]
  exact q.flat i

theorem Family.unique {i l : J} (p : dist a (x+v i) ≤ ↑(w+2)*period (j+h+h))
    (b : dist a (x+v l) ≤ ↑(w+2)*period (j+h+h)) : i = l := by
  by_contra ne
  have le := dist_triangle_left (x+v i) (x+v l) a
  rw [dist_add_left] at le
  linarith only [p,b,le,q.split i l ne]


end Arc
end CutOverlaps.Dictionary.MetricCode
end

/-! Sum a price over a partition and interchange a local list
with a finite sampling of translations. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Arc
open Windows Book
variable {Ω J I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {E D : Set Ω} {a t b W : ℝ}

omit [IsFiniteMeasure μ] in
theorem parts (P : Cells Ω) (S : Set Ω) :
    μ.real S ≤ ∑ B ∈ P.parts, μ.real (S ∩ B) := by
  have q := measureReal_biUnion_finset_le (μ:=μ) P.parts (fun B => S ∩ B)
  rw [P.cover] at q
  exact q

theorem weighted (P : Cells Ω) (meas : MeasurableSet D)
    (bound : ∀ B ∈ P.parts, μ.real (E ∩ B) ≤ W * μ.real (D ∩ B)) :
    μ.real E ≤ W * μ.real D := by
  refine (parts μ P E).trans ((Finset.sum_le_sum bound).trans_eq ?_)
  rw [←Finset.mul_sum,P.mass_sum μ meas]

variable [Fintype J] {S : J → Set Ω}

theorem across (P : Cells Ω) (meas : MeasurableSet D)
    (bound : ∀ B ∈ P.parts, (∑ i, μ.real (S i ∩ B)) ≤ W * μ.real (D ∩ B)) :
    (∑ i, μ.real (S i)) ≤ W * μ.real D := by
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => parts μ P (S i))).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum bound).trans_eq ?_
  rw [←Finset.mul_sum,P.mass_sum μ meas]

theorem lists (L : Finset I) (f : I → J → Set Ω)
    (few : L.card * tolerance t ≤ a) (nn : 0 ≤ W)
    (cover : ∀ i, ∀ x ∈ S i, ∃ l ∈ L, x ∈ f l i)
    (pay : ∀ l ∈ L, ∑ i, μ.real (f l i) ≤ tolerance b * W) :
    (∑ i, μ.real (S i)) ≤ a * tolerance (b-t) * W := by
  have sub (i) : S i ⊆ ⋃ l ∈ L, f l i := by
    intro x hx
    obtain ⟨l,hl,h⟩ := cover i x hx
    exact mem_iUnion₂.mpr ⟨l,hl,h⟩
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    (measureReal_mono (sub i) (measure_ne_top μ _)).trans
      (measureReal_biUnion_finset_le L _))).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_card_nsmul _ _ _ pay).trans ?_
  rw [nsmul_eq_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ nn
  have le := mul_le_mul_of_nonneg_right few (tolerance_pos (b-t)).le
  rwa [mul_assoc,←Grid.tolerance_add,add_sub_cancel] at le


end Arc
end CutOverlaps.Dictionary.MetricCode
end

/-! On a fixed fine target the index of the translation is unique.
The choice of index has disappeared by the time a projected
small-ball estimate is applied. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Arc
open Windows Book
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
variable {J : Type*} {j h w R : ℕ} {u : Mode K} {z : Space K}
    {v : J → Space K} {x y : Path A} {a : Space K} {H B S E : Set (Path A)}

def piece (j h w : ℕ) (a b : Space K) :=
  {x | dist a (Natural.code r norm x + b) ≤ ↑(w+2)*period (j+h+h)}

def allPieces (j h w : ℕ) (a : Space K) (v : J → Space K) :=
  ⋃ i, piece r norm j h w a (v i)

theorem piece_meas (j h w : ℕ) (a b : Space K) :
    MeasurableSet (piece r norm j h w a b) :=
  measurableSet_le (measurable_const.dist ((Natural.measurable r norm).add measurable_const))
    measurable_const

variable [Fintype J] (q : Family j h w R u z v)

include q in
theorem single (mS : MeasurableSet S) (a : Space K) :
    (∑ i, p.law.real (S ∩ piece r norm j h w a (v i))) =
      p.law.real (S ∩ allPieces r norm j h w a v) := by
  have dis : Set.PairwiseDisjoint (↑(Finset.univ : Finset J) : Set J)
      (fun i => S ∩ piece r norm j h w a (v i)) :=
    fun _ _ _ _ ne => disjoint_left.mpr (fun _ hx hy => ne (q.unique hx.2 hy.2))
  rw [←measureReal_biUnion_finset dis (fun i _ => mS.inter (piece_meas r norm _ _ _ a (v i)))]
  simp only [allPieces,inter_iUnion,Finset.mem_univ,iUnion_true]

structure Control (u : Mode K) (j h : ℕ) (t : ℝ) (E : Set (Path A)) : Prop where
  fixed : Forecast.fixed (PrefixReport.report r (j+h)) E
  small : ∀ B ∈ (PrefixReport.report r j).parts, ∀ (w : ℕ) (z : Space K),
    p.law.real ((B ∩ Eᶜ) ∩ {x | dist z (Past.observed r norm u x) ≤ w*period (j+h)}) ≤
      Natural.options K (w+2) * (tolerance t * p.law.real B)


end Arc
end CutOverlaps.Dictionary.MetricCode
end

/-! Separation gains the size of the family. The two exceptional
events are charged once, independently of the number of centers. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Arc
open Windows Book
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] (μ : Measure Ω)
    [IsFiniteMeasure μ] {G E₁ E₂ : Set Ω} {a b W : ℝ}

theorem exclude (D : Set Ω) :
    μ.real (G ∩ D) ≤ μ.real (G ∩ E₁) + μ.real (G ∩ E₂) + μ.real ((E₁ᶜ ∩ E₂ᶜ) ∩ D) := by
  have sub : G ∩ D ⊆ G ∩ E₁ ∪ G ∩ E₂ ∪ ((E₁ᶜ ∩ E₂ᶜ) ∩ D) := by
    rintro x ⟨hx,h⟩
    by_cases a : x ∈ E₁
    · exact Or.inl (Or.inl ⟨hx,a⟩)
    by_cases b : x ∈ E₂
    · exact Or.inl (Or.inr ⟨hx,b⟩)
    exact Or.inr ⟨⟨a,b⟩,h⟩
  exact (measureReal_mono sub (measure_ne_top μ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl))

theorem average (D : J → Set Ω) (h₁ : μ.real (G ∩ E₁) ≤ a)
    (h₂ : μ.real (G ∩ E₂) ≤ a)
    (paid : (∑ i, μ.real ((E₁ᶜ ∩ E₂ᶜ) ∩ D i)) ≤ Fintype.card J * b) :
    (∑ i, μ.real (G ∩ D i)) ≤ Fintype.card J * (2*a+b) := by
  have h (i) (_ : i ∈ (Finset.univ : Finset J)) : μ.real (G ∩ D i) ≤
      (a+a) + μ.real ((E₁ᶜ ∩ E₂ᶜ) ∩ D i) :=
    (exclude μ (D i)).trans (add_le_add (add_le_add h₁ h₂) le_rfl)
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,two_mul,mul_add
    (Fintype.card J:ℝ) (a+a) b]
  exact add_le_add le_rfl paid

theorem discount {t d : ℝ} (nn : 0 ≤ W) (many : 1 ≤ Fintype.card J * tolerance a)
    (le : d ≤ t+a) : W * tolerance t ≤ Fintype.card J * (W * tolerance d) := by
  have pay := mul_le_mul_of_nonneg_left many (mul_nonneg nn (tolerance_pos t).le)
  rw [mul_one] at pay
  refine pay.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (tolerance_anti le) nn) (Nat.cast_nonneg _)))
  rw [Grid.tolerance_add]
  ring


end Arc
end CutOverlaps.Dictionary.MetricCode
end

/-! An eligible middle prefix lies entirely in a ball visible at
the first cut. Within that prefix the target lies in a thinner tube. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Arc
open Windows Book
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] (p : Process A)
variable {J : Type*} {j h w R : ℕ} {u : Mode K} {z : Space K}
    {v : J → Space K} {x y : Path A} {a : Space K} {H B S E : Set (Path A)}
variable {E₁ E₂ : Set (Path A)} {t₁ t₂ : ℝ}

def window (j h w R : ℕ) (a z : Space K) :=
  {x | dist (a-z) (Natural.code r norm x) ≤ ↑(R+(w+2)+2)*period (j+h)}

theorem window_meas [Nonempty A] (j h w R : ℕ) (a z : Space K) :
    MeasurableSet (window r norm j h w R a z) :=
  measurableSet_le (measurable_const.dist (Natural.measurable r norm)) measurable_const

variable (q : Family j h w R u z v)
include q

theorem room (hb : B ∈ (PrefixReport.report r (j+h)).parts)
    (hx : x ∈ B) (hit : x ∈ allPieces r norm j h w a v) : B ⊆ window r norm j h w R a z := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hit
  obtain ⟨m,close⟩ := Book.root_center r norm hb
  intro y hy
  unfold window
  rw [mem_setOf_eq,Nat.cast_add,add_mul,Nat.cast_ofNat]
  refine (dist_triangle _ (Natural.code r norm x) _).trans (add_le_add (q.near i hi) ?_)
  rw [two_mul]
  exact (dist_triangle_left _ _ m).trans (add_le_add (close x hx) (close y hy))

theorem thin (cut : Control r norm p u (j+h) h t₂ E₂)
    (hb : B ∈ (PrefixReport.report r (j+h)).parts) (a : Space K) :
    p.law.real ((B ∩ E₂ᶜ) ∩ allPieces r norm j h w a v) ≤
      Natural.options K (R+2*(w+2)+2) * (tolerance t₂ * p.law.real B) := by
  refine (measureReal_mono ?_).trans (cut.small B hb (R+2*(w+2)) (Packet.view u (a-z)))
  rintro x ⟨hx,hx'⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
  exact ⟨hx,q.transverse i hi⟩

theorem eligible (hb : B ∈ (PrefixReport.report r (j+h)).parts)
    (known : Forecast.fixed (PrefixReport.report r (j+h)) S)
    (live : ((S ∩ allPieces r norm j h w a v) ∩ B).Nonempty) :
    B ⊆ S ∩ window r norm j h w R a z := by
  obtain ⟨x,⟨hx,hit⟩,bx⟩ := live
  have seen := known x hx
  rw [(PrefixReport.report r (j+h)).eq_of_mem hb bx] at seen
  exact subset_inter seen (room r norm q hb bx hit)


end Arc
end CutOverlaps.Dictionary.MetricCode
end

/-! Extract one simultaneous stage from the uniform tube theorem,
retaining the prefix measurability of each exceptional event. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Arc
open Windows Book
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
variable {J : Type*} {j h w R : ℕ} {u : Mode K} {z : Space K}
    {v : J → Space K} {x y : Path A} {a : Space K} {H B S E : Set (Path A)}
variable {D δ ε γ : ℝ}

structure Stage (j h : ℕ) (D δ ε c : ℝ) (G : Set (Path A)) : Prop where
  fixed : Forecast.fixed (PrefixReport.report r (j+h)) G
  test : ∀ u : Mode K, ∃ E : Set (Path A),
    Control r norm p u j h ((slope D δ u - 3*ε)*h) E ∧
      p.law.real (G ∩ E) ≤ tolerance (c*h)

omit [Nonempty A] in
theorem stages (input : Tube.Uniform r norm p D δ) (pe : 0 < ε) (pg : 0 < γ) :
    ∃ b : ℕ, 0 < b ∧ ∃ a : ℝ, 0 < a ∧ ∀ N : ℕ, 0 < N → ∀ j : ℕ,
      ∃ G : Set (Path A), p.law.real Gᶜ ≤ γ ∧ Stage r norm p j (b*N) D δ ε a G := by
  obtain ⟨b,pb,s,ps,cut⟩ := input ε pe γ pg
  refine ⟨b,pb,s,ps,fun N pn j => ?_⟩
  obtain ⟨G,fixed,good,test⟩ := cut N pn j
  refine ⟨G,good,fixed,fun u => ?_⟩
  obtain ⟨E,known,each⟩ := test u
  refine ⟨E,⟨known,fun H hb => (each H hb).2⟩,rows p.law (PrefixReport.report r j) ?_⟩
  intro H hb
  rw [←inter_assoc]
  exact (each H hb).1


end Arc
end CutOverlaps.Dictionary.MetricCode
end

/-! Shrinking the exponent absorbs fixed multiplicities. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Arc
open Windows Book

theorem absorb {a b : ℝ} (ab : a < b) (C : ℝ) {t : ℝ} (pt : 0 < t) :
    ∀ᶠ n : ℕ in atTop, C * tolerance (b*n) ≤ t * tolerance (a*n) := by
  filter_upwards [(Book.decay (sub_pos.mpr ab) C).eventually_lt_const pt] with n hn
  have eq : b*n = (b-a)*n + a*n := by ring
  rw [eq,Grid.tolerance_add,←mul_assoc]
  exact mul_le_mul_of_nonneg_right hn.le (tolerance_pos _).le

theorem shrink {b δ : ℝ} (pb : 0 < b) (pd : 0 < δ) (C : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop,
      2*tolerance (b*n) + C*tolerance (δ*n) ≤ tolerance (a*n) := by
  let a := min b δ/2
  have pos := lt_min pb pd
  have le : a < min b δ := half_lt_self pos
  have pt : (0:ℝ) < 1/2 := by norm_num
  refine ⟨a,half_pos pos,?_⟩
  filter_upwards [absorb (le.trans_le (min_le_left _ _)) 2 pt,
    absorb (le.trans_le (min_le_right _ _)) C pt] with n first second
  exact (add_le_add first second).trans_eq (by ring)


end Arc
end CutOverlaps.Dictionary.MetricCode
end

/-! The two costs multiply. The first exceptional set is already
decided at the middle cut and the second is fixed independently of
the index and target. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Arc
open Windows Book
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
variable {J : Type*} {j h w R : ℕ} {u : Mode K} {z : Space K}
    {v : J → Space K} {x y : Path A} {a : Space K} {H B S E : Set (Path A)}
variable {E₁ E₂ : Set (Path A)} {t₁ t₂ : ℝ}
variable (q : Family j h w R u z v)
include q

theorem local_mass (cut : Control r norm p u (j+h) h t₂ E₂)
    (known : Forecast.fixed (PrefixReport.report r (j+h)) S) (a : Space K) :
    p.law.real ((S ∩ E₂ᶜ) ∩ allPieces r norm j h w a v) ≤
      (Natural.options K (R+2*(w+2)+2) * tolerance t₂) *
        p.law.real (S ∩ window r norm j h w R a z) := by
  apply weighted p.law (PrefixReport.report r (j+h)) (known.meas.inter (window_meas _ _ _ _ _ _ _ _))
  intro B hb
  rcases (((S ∩ E₂ᶜ) ∩ allPieces r norm j h w a v) ∩ B).eq_empty_or_nonempty with e|live
  · rw [e,measureReal_empty]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (tolerance_pos _).le) measureReal_nonneg
  have nonempty : ((S ∩ allPieces r norm j h w a v) ∩ B).Nonempty := by
    obtain ⟨x,hx⟩ := live
    exact ⟨x,⟨hx.1.1.1,hx.1.2⟩,hx.2⟩
  rw [inter_eq_self_of_subset_right (eligible r norm q hb known nonempty),mul_assoc]
  refine (measureReal_mono ?_).trans (thin r norm p q cut hb a)
  exact fun _ hx => ⟨⟨hx.2,hx.1.1.2⟩,hx.1.2⟩

def options (K : Type*) [Fintype K] (R w : ℕ) : ℝ :=
  (Natural.options K (R+2*(w+2)+2):ℝ) * Natural.options K (R+(w+2)+2+2)

omit q in
theorem options_nn (K : Type*) [Fintype K] (R w : ℕ) : 0 ≤ options K R w :=
  mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem price [Fintype J] (first : Control r norm p (ambient K) j h t₁ E₁)
    (second : Control r norm p u (j+h) h t₂ E₂)
    (hb : H ∈ (PrefixReport.report r j).parts) (a : Space K) :
    (∑ i, p.law.real (((H ∩ E₁ᶜ) ∩ E₂ᶜ) ∩ piece r norm j h w a (v i))) ≤
      tolerance (t₁+t₂) * (options K R w * p.law.real H) := by
  have knownH : Forecast.fixed (PrefixReport.report r j) H := by
    intro x hx
    rw [(PrefixReport.report r j).eq_of_mem hb hx]
  have known := (knownH.mono (Tube.nested r (Nat.le_add_right j h))).inter first.fixed.compl
  rw [single r norm p q (known.meas.inter second.fixed.compl.meas)]
  have low := first.small H hb (R+(w+2)+2) (a-z)
  simp only [Past.observed,ambient_eq] at low
  refine (local_mass r norm p q second known a).trans ((mul_le_mul_of_nonneg_left low
    (mul_nonneg (Nat.cast_nonneg _) (tolerance_pos _).le)).trans_eq ?_)
  rw [Grid.tolerance_add]
  unfold options
  ring


end Arc
end CutOverlaps.Dictionary.MetricCode
end

/-! Summing over a local covering list costs the prescribed
entropy threshold. No union over starting prefixes is needed. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Arc
open Windows Book
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
variable {J : Type*} {j h w R : ℕ} {u : Mode K} {z : Space K}
    {v : J → Space K} {x y : Path A} {a : Space K} {H B S E : Set (Path A)}
variable {E₁ E₂ : Set (Path A)} {t₁ t₂ : ℝ} {T : Finset (Axis K)} (d : detects T)
variable (q : Family j h w R u z v)

def cost (T : Finset (Axis K)) (R w : ℕ) := count T (1+R+w) * options K R w

theorem cost_nn (T : Finset (Axis K)) (R w : ℕ) : 0 ≤ cost T R w :=
  mul_nonneg (count_nn _ _) (options_nn _ _ _)

include q d

theorem local_list (hb : H ∈ (PrefixReport.report r j).parts) (t : ℝ) :
    ∃ L : Finset (Space K), L.card * tolerance t ≤ count T (1+R+w) ∧
      ∀ i, ∀ x ∈ H ∩ shifted r norm p T j (h+h) t w (v i),
        ∃ a ∈ L, x ∈ piece r norm j h w a (v i) := by
  obtain ⟨m,close⟩ := root_center r norm hb
  obtain ⟨L,few,see⟩ := Book.cover r norm p d j (h+h) w (1+R) t (m+z)
  refine ⟨L,few,?_⟩
  rintro i x ⟨hx,hit⟩
  have near : dist (m+z) (Natural.code r norm x + v i) ≤ ↑(1+R)*period j := by
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (dist_add_add_le _ _ _ _).trans (add_le_add (close x hx)
      ((q.short i).trans (mul_le_mul_of_nonneg_left (smaller j h) (Nat.cast_nonneg _))))
  obtain ⟨a,ha,good⟩ := see _ hit near
  exact ⟨a,ha,by rw [piece,mem_setOf_eq,Nat.add_assoc]; exact good⟩

theorem total [Fintype J] (first : Control r norm p (ambient K) j h t₁ E₁)
    (second : Control r norm p u (j+h) h t₂ E₂) (t : ℝ) :
    (∑ i, p.law.real ((E₁ᶜ ∩ E₂ᶜ) ∩ shifted r norm p T j (h+h) t w (v i))) ≤
      cost T R w * tolerance (t₁+t₂-t) := by
  have normed := probReal_univ (μ:=p.law)
  refine (across p.law (PrefixReport.report r j) MeasurableSet.univ
    (W:=cost T R w * tolerance (t₁+t₂-t)) ?_).trans_eq (by rw [normed,mul_one])
  intro H hb
  obtain ⟨L,few,ok⟩ := local_list r norm p d q hb t
  let f (a : Space K) (i : J) := ((H ∩ E₁ᶜ) ∩ E₂ᶜ) ∩ piece r norm j h w a (v i)
  have pay (a) (_ : a ∈ L) := price r norm p q first second hb a
  refine (lists p.law L f few (mul_nonneg (options_nn _ _ _) measureReal_nonneg)
    ?_ pay).trans_eq ?_
  swap
  · rw [univ_inter]
    unfold cost
    ring
  intro i x hx
  obtain ⟨a,ha,hit⟩ := ok i x ⟨hx.2,hx.1.2⟩
  exact ⟨a,ha,⟨⟨hx.2,hx.1.1.1⟩,hx.1.1.2⟩,hit⟩


end Arc
end CutOverlaps.Dictionary.MetricCode
end

/-! Arithmetic of the two-stage test. First use ambient dimension
D, then D-1+2δ on the transverse projection. Summing the centers
and averaging the arc leaves a strict exponential saving. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Arc
open Windows Book
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
variable {J : Type*} {j h w R : ℕ} {u : Mode K} {z : Space K}
    {v : J → Space K} {x y : Path A} {a : Space K} {H B S E : Set (Path A)}
variable {D δ ε b : ℝ} {G₁ G₂ : Set (Path A)}
    {T : Finset (Axis K)} (d : detects T)

def threshold (D ε : ℝ) (h : ℕ) := (D+2*ε)*↑(h+h)

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem saving (le : 11*ε ≤ δ) (dir : u.val ≠ 0) (D : ℝ) (h : ℕ) :
    δ*h ≤ (slope D δ (ambient K) - 3*ε)*h + (slope D δ u - 3*ε)*h -
      threshold D ε h + (1-ε)*h := by
  rw [slope_ambient,Windows.slope,if_neg dir,threshold,Nat.cast_add]
  linarith only [mul_le_mul_of_nonneg_right le (Nat.cast_nonneg h)]

include d in
theorem two [Fintype J] (q : Family j h w R u z v) (le : 11*ε ≤ δ)
    (many : 1 ≤ Fintype.card J * tolerance ((1-ε)*h))
    (one : Stage r norm p j h D δ ε b G₁)
    (second : Stage r norm p (j+h) h D δ ε b G₂) :
    (∑ i, p.law.real ((G₁ ∩ G₂) ∩ shifted r norm p T j (h+h) (threshold D ε h) w (v i))) ≤
      Fintype.card J * (2*tolerance (b*h) + cost T R w * tolerance (δ*h)) := by
  obtain ⟨E₁,first,ex₁⟩ := one.test (ambient K)
  obtain ⟨E₂,next,ex₂⟩ := second.test u
  refine average p.law _ (E₁:=E₁) (E₂:=E₂) ?_ ?_ ?_
  · exact (measureReal_mono (inter_subset_inter inter_subset_left Subset.rfl)).trans ex₁
  · exact (measureReal_mono (inter_subset_inter inter_subset_right Subset.rfl)).trans ex₂
  exact (total r norm p d q first next _).trans
    (discount (cost_nn _ _ _) many (saving le q.direction D h))


end Arc
end CutOverlaps.Dictionary.MetricCode
end

/-! One high-mass prefix event works for every short arc through
every rotation. It can be fixed before drawing an arc. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Arc
open Windows Book
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
variable {J : Type*} {j h w R : ℕ} {u : Mode K} {z : Space K}
    {v : J → Space K} {x y : Path A} {a : Space K} {H B S E : Set (Path A)}
variable {T : Finset (Axis K)} (d : detects T) {D δ ε γ : ℝ}

def Test (T : Finset (Axis K)) (D ε γ a : ℝ) (j h w R : ℕ) :=
  ∃ G : Set (Path A), Forecast.fixed (PrefixReport.report r (j+h+h)) G ∧
    p.law.real Gᶜ ≤ γ ∧
    ∀ m : ℕ, 1 ≤ m * tolerance ((1-ε)*h) →
    ∀ (u : Mode K) (z : Space K) (v : Fin m → Space K), Family j h w R u z v →
      (∑ i, p.law.real (G ∩ shifted r norm p T j (h+h) (threshold D ε h) w (v i))) ≤
        m * tolerance (a*h)

def Uniform (T : Finset (Axis K)) (D ε γ : ℝ) :=
  ∃ b : ℕ, 0 < b ∧ ∀ w R : ℕ, ∃ a : ℝ, 0 < a ∧
    ∀ᶠ N : ℕ in atTop, ∀ j : ℕ, Test r norm p T D ε γ a j (b*N) w R

include d in
theorem uniform (input : Tube.Uniform r norm p D δ) (pe : 0 < ε)
    (le : 11*ε ≤ δ) (pg : 0 < γ) : Uniform r norm p T D ε γ := by
  obtain ⟨b,pb,c,pc,cut⟩ := stages r norm p input pe (half_pos pg)
  refine ⟨b,pb,fun w R => ?_⟩
  have pd : 0 < δ := (mul_pos (by norm_num : (0:ℝ)<11) pe).trans_le le
  obtain ⟨a,pa,pay⟩ := shrink pc pd (cost T R w)
  obtain ⟨n,hn⟩ := eventually_atTop.mp pay
  refine ⟨a,pa,?_⟩
  filter_upwards [eventually_ge_atTop n,eventually_gt_atTop 0] with N large pn j
  let h := b*N
  have bill := hn h (large.trans (Nat.le_mul_of_pos_left N pb))
  obtain ⟨G₁,good₁,one⟩ := cut N pn j
  obtain ⟨G₂,good₂,second⟩ := cut N pn (j+h)
  have finer := Tube.nested r (Nat.le_add_right (j+h) h)
  refine ⟨G₁ ∩ G₂,(one.fixed.mono finer).inter second.fixed,?_,?_⟩
  · rw [compl_inter]
    exact (measureReal_union_le _ _).trans ((add_le_add good₁ good₂).trans_eq (add_halves γ))
  intro m many u z v q
  have many' : 1 ≤ Fintype.card (Fin m) * tolerance ((1-ε)*h) := by
    rw [Fintype.card_fin]
    exact many
  have bound := two r norm p d q le many' one second
  rw [Fintype.card_fin] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left bill (Nat.cast_nonneg _))


end Arc
end CutOverlaps.Dictionary.MetricCode
end

/-! Complete list and discrete arc estimates from a strict quotient gap. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Arc
open Windows Book
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
variable {J : Type*} {j h w R : ℕ} {u : Mode K} {z : Space K}
    {v : J → Space K} {x y : Path A} {a : Space K} {H B S E : Set (Path A)}

def lower (D ε : ℝ) (h : ℕ) := (D+ε)*↑(h+h)

structure Lists (T : Finset (Axis K)) (D ε : ℝ) : Prop where
  typical : ∀ γ : ℝ, 0 < γ → ∀ᶠ h : ℕ in atTop, ∀ j : ℕ,
    p.law.real (table r norm p T j (h+h) (lower D ε h))ᶜ ≤ γ
  shifted : ∀ w : ℕ, ∀ᶠ h : ℕ in atTop, ∀ (j : ℕ) (v : Space K),
    p.law.real ((table r norm p T j (h+h) (threshold D ε h))ᶜ ∩
      Book.shifted r norm p T j (h+h) (lower D ε h) w v) ≤ tolerance (ε*h)
  sampled : ∀ γ : ℝ, 0 < γ → Uniform r norm p T D ε γ

theorem of_strict (hp : p.Positive)
    (gap : 1 ≤ dim r norm p → imageGap (Natural.image r norm p) s (dim r norm p)) :
    ∃ T : Finset (Axis K), detects T ∧ ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/16 ∧
      Lists r norm p T (dim r norm p) ε := by
  obtain ⟨T,d,δ,pd,tubes,usual,off⟩ := Book.of_strict r norm p hp gap
  let ε := min (δ/11) (1/16)
  let D := dim r norm p
  have pe : 0 < ε := lt_min (by positivity) (by norm_num)
  have le : 11*ε ≤ δ := by
    have h : ε ≤ δ/11 := min_le_left _ _
    linarith only [h]
  refine ⟨T,d,ε,pe,min_le_right _ _,?_,?_,fun _ pg => uniform r norm p d tubes pe le pg⟩
  · intro γ pg
    obtain ⟨N,hn⟩ := eventually_atTop.mp (usual ε pe γ pg)
    filter_upwards [eventually_ge_atTop N] with h high j
    exact hn (h+h) (high.trans (Nat.le_add_right _ _)) j
  intro w
  filter_upwards [absorb (show ε < 2*ε by linarith only [pe]) (off_cost T w) zero_lt_one]
    with h cheap j v
  have equal : threshold D ε h - lower D ε h = 2*ε*h := by
    rw [threshold,lower,Nat.cast_add]
    ring
  rw [one_mul] at cheap
  exact (off j (h+h) w _ _ v).trans (by rw [equal]; exact cheap)


end Arc
end CutOverlaps.Dictionary.MetricCode
end
