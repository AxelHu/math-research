import CutOverlaps.AngleThreshold
import CutOverlaps.HeavyNeighbors
import CutOverlaps.RotationWindows
import CutOverlaps.SlopeDiameter
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Discard arbitrary bad atoms from a finite partition. The accounting
is entirely unnormalized, and may include all null atoms. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Porosity
open Windows

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

theorem remove (P : Cells Ω) (pay : Set Ω → ℝ) (valid : Set Ω → Prop)
    {price γ : ℝ} (pos : 0 < price)
    (nn : ∀ H ∈ P.parts, 0 ≤ pay H)
    (total : ∑ H ∈ P.parts, pay H ≤ γ*price)
    (good : ∀ H ∈ P.parts, 0 < μ.real H → pay H ≤ μ.real H * price → valid H) :
    ∃ G, MeasurableSet G ∧ μ.real G ≤ γ ∧ ∀ x ∉ G, valid (P.atPoint x) := by
  let G := {x | ¬ valid (P.atPoint x)}
  have mg : MeasurableSet G := by
    apply Angles.cells_measurable P
    intro x hx y hy
    simpa only [G,Set.mem_setOf_eq,P.stable hy] using hx
  refine ⟨G,mg,?_,fun _ hx => not_not.mp hx⟩
  apply le_of_mul_le_mul_right _ pos
  rw [←P.mass_sum μ mg,Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum ?_) total
  intro H hH
  have cheap : μ.real (G ∩ H) ≤ μ.real H := measureReal_mono inter_subset_right
  rcases (measureReal_nonneg (μ:=μ) (s:=H)).eq_or_lt with dead|live
  · exact (mul_nonpos_of_nonpos_of_nonneg (cheap.trans_eq dead.symm) pos.le).trans (nn H hH)
  by_cases fits : pay H ≤ μ.real H * price
  · have miss : G ∩ H = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
      hx.1 ((P.eq_of_mem hH hx.2).symm ▸ good H hH live fits)
    rw [miss,measureReal_empty,zero_mul]
    exact nn H hH
  exact (mul_le_mul_of_nonneg_right cheap pos.le).trans (le_of_not_ge fits)

end Porosity
end CutOverlaps.Dictionary.MetricCode
end

/-! The ambient upper excess absorbs the same integrated lower error
that pays for a projection. Consequently a single nonnegative tariff
controls every direction, including directions selected from the atom. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Porosity
open Windows
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F C : Cells Ω) {D δ ε : ℝ} {e : Ω → ℝ} {k : ℕ} {H : Set Ω}

def excess (D : ℝ) (k : ℕ) (e : Ω → ℝ) (H : Set Ω) :=
  ((∫ x in H, score μ univ F C x ∂μ) + ∫ x in H, e x ∂μ) - μ.real H * (D*k)

theorem excess_nn (mh : MeasurableSet H)
    (low : μ.real H * (D*k) ≤ entropy μ H F C + ∫ x in H, e x ∂μ) :
    0 ≤ excess μ F C D k e H :=
  sub_nonneg.mpr (low.trans (add_le_add
    (predict μ mh MeasurableSet.univ (subset_univ H) F (fun _ => Subset.rfl)) le_rfl))

theorem excess_sum (P : Cells Ω) (it : Integrable e μ)
    (small : (∫ x, e x ∂μ) ≤ ε*k) (high : entropy μ univ F C ≤ (D+ε)*k) :
    ∑ H ∈ P.parts, excess μ F C D k e H ≤ 2*ε*k := by
  have a := P.integral_sum μ MeasurableSet.univ (score_integrable μ Set.univ F C)
  have b := P.integral_sum μ MeasurableSet.univ it
  have c := P.mass_sum μ MeasurableSet.univ
  simp only [univ_inter,probReal_univ,setIntegral_univ] at a b c
  unfold excess
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul,←a,←b,c,one_mul]
  rw [entropy,setIntegral_univ] at high
  linarith only [high,small]

theorem fibre (mh : MeasurableSet H) (P : Cells Ω) {J : ℝ}
    (low : μ.real H * ((D-1+2*δ)*k) ≤ entropy μ H P C + ∫ x in H, e x ∂μ)
    (fine : entropy μ H P F ≤ μ.real H * J) :
    entropy μ H F (C.pair P) ≤ μ.real H * ((1-2*δ)*k+J) + excess μ F C D k e H := by
  have estimate := predict μ mh MeasurableSet.univ (subset_univ H) F
    (show C.refines C from fun _ => Subset.rfl)
  have extra := (entropy_mono μ mh P (show (C.pair F).refines F from
    fun _ => inter_subset_right)).trans fine
  unfold excess
  linarith only [low,estimate,extra,balance μ H F C P]

end Porosity
end CutOverlaps.Dictionary.MetricCode
end

/-! A common past exception leaves a small entropy in every line fibre.
The direction may depend on the whole past atom. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Porosity
open Windows
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

variable {k j m : ℕ} {D δ ρ ε γ : ℝ} {H : Set (Path A)}
variable {T : Finset (Axis K)} (h : detects T)

def fibreEntropy (T : Finset (Axis K)) (j k : ℕ) (ρ : ℝ) (μ : Measure (Path A)) :=
  ∀ u : Mode K, u.val ≠ 0 →
    entropy μ univ ((readings r norm T).cell 0 (j+k))
      (((readings r norm T).cell 0 j).pair (actualGrid r norm (j+k) u)) ≤
      (1-ρ)*((1-ρ)*k)

theorem thin_fibre (le : 2*ρ ≤ δ) (large : Natural.fee K 4 ≤ ρ*k)
    (mh : MeasurableSet H) (live : 0 < p.law.real H) {e : Path A → ℝ}
    (low : ∀ u : Mode K, p.law.real H * (slope D δ u * k) ≤
      entropy p.law H (actualGrid r norm (j+k) u) ((readings r norm T).cell 0 j) +
        ∫ y in H, e y ∂p.law)
    (cheap : excess p.law ((readings r norm T).cell 0 (j+k)) ((readings r norm T).cell 0 j)
      D k e H ≤ p.law.real H * (ρ*k))
    (h : detects T) :
    fibreEntropy r norm T j k ρ (ProbabilityTheory.cond p.law H) := by
  intro u hu
  have a := low u
  rw [Windows.slope,if_neg hu] at a
  have estimate := fibre p.law ((readings r norm T).cell 0 (j+k)) ((readings r norm T).cell 0 j)
    mh _ a (from_atlas r norm p h mh (j+k) u 0)
  apply le_of_mul_le_mul_left _ live
  rw [←normalized_entropy p.law mh]
  refine estimate.trans ((add_le_add le_rfl cheap).trans ?_)
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ live.le
  linarith only [large,mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α:=ℝ) k),
    mul_nonneg (sq_nonneg ρ) (Nat.cast_nonneg (α:=ℝ) k)]

include h in
theorem many {D δ : ℝ} (profile : Uniform r norm p T D δ)
    (pc : 0 < ρ) (le : 2*ρ ≤ δ) (pg : 0 < γ) :
    ∀ᶠ k : ℕ in atTop, ∀ j m : ℕ, ∃ G, MeasurableSet G ∧ p.law.real G ≤ γ ∧
      ∀ x ∉ G, let B := (Grid.past A m).atPoint x
        0 < p.law.real B ∧ fibreEntropy r norm T j k ρ (ProbabilityTheory.cond p.law B) := by
  obtain ⟨L,pos,pay⟩ := Frames.Pace.stretch (Natural.fee K 4) pc
  filter_upwards [profile _ (half_pos (mul_pos pg pc)),eventually_ge_atTop L] with k good lk j m
  obtain ⟨up,e,it,_,small,all⟩ := good j
  let F := (readings r norm T).cell 0 (j+k)
  let C := (readings r norm T).cell 0 j
  let P := Grid.past A m
  have pk : 0 < (k:ℝ) := Nat.cast_pos.mpr (pos.trans_le lk)
  apply remove p.law P (excess p.law F C D k e)
    (fun B => 0 < p.law.real B ∧ fibreEntropy r norm T j k ρ (ProbabilityTheory.cond p.law B))
    (mul_pos pc pk)
  · intro U hU
    obtain ⟨x,rfl⟩ := P.represented hU
    exact excess_nn p.law F C (P.meas x) (all m x 0).2
  · refine (excess_sum p.law F C P it small (up 0)).trans ?_
    exact le_of_eq (by ring)
  intro U hU live cheap
  obtain ⟨x,rfl⟩ := P.represented hU
  exact ⟨live,thin_fibre r norm p le (pay.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr lk) pc.le)) (P.meas x) live
    (all m x 0).1 cheap h⟩

end Porosity
end CutOverlaps.Dictionary.MetricCode
end

/-! In a tube of length W coarse meshes and thickness two fine
meshes, all heavy points occupy a small list of fine cells. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Porosity
open Windows
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

variable {k j m : ℕ} {D δ ρ ε γ : ℝ} {H : Set (Path A)}
variable {T : Finset (Axis K)}
variable (μ : Measure (Path A)) [IsProbabilityMeasure μ]

theorem projected_neighbors (u : Mode K) (l : ℕ) (x : Path A) :
    ∃ U : Finset (Set (Path A)), U.card ≤ Natural.options K 2 ∧
      (∀ S ∈ U, MeasurableSet S) ∧
      ∀ y, dist (Past.observed r norm u x) (Past.observed r norm u y) ≤ 2*period l →
        (actualGrid r norm l u).atPoint y ∈ U := by
  let g (z : Path A) := (Natural.grid K).cell l (Past.observed r norm u z)
  let V (i : K → Fin 5) := {z | g z = fun j => g x j + ((i j).val:ℤ) - 2}
  refine ⟨Finset.univ.image V,Finset.card_image_le.trans ?_,?_,?_⟩
  · simp [Natural.options]
  · intro S hS
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hS
    exact Past.mesh_measurable _ l (Past.observed_meas r norm u) (measurableSet_singleton _)
  intro y near
  have a : (2:ℝ)^l * dist (Past.observed r norm u x) (Past.observed r norm u y) ≤ (2:ℕ) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_left near (show 0 ≤ (2:ℝ)^l by positivity),
      TestGeometry.cancel_period l]
  have lo (i) : g x i ≤ g y i + 2 := by exact_mod_cast Natural.neighbor a i
  have hi (i) : g y i ≤ g x i + 2 := by
    rw [dist_comm] at a
    exact_mod_cast Natural.neighbor a i
  let e : K → Fin 5 := fun i => ⟨(g y i + 2 - g x i).toNat,by have := hi i; omega⟩
  refine Finset.mem_image.mpr ⟨e,Finset.mem_univ _,?_⟩
  have code : g y = fun i => g x i + ((e i).val:ℤ) - 2 := by
    funext i
    have := lo i
    dsimp only [e]
    omega
  change {z | g z = _} = {z | g z = g y}
  rw [code]

def census (T : Finset (Axis K)) (W : ℕ) := Angles.boxes ↥T W * Natural.options K 2

def rich (T : Finset (Axis K)) (μ : Measure (Path A)) (u : Mode K) (j k : ℕ) (t : ℝ) :=
  Angles.heavy μ ((readings r norm T).cell 0 (j+k))
    (((readings r norm T).cell 0 j).pair (actualGrid r norm (j+k) u)) t

theorem tube (T : Finset (Axis K)) (u : Mode K) (j k W : ℕ) (t : ℝ) (x : Path A) :
    ∃ S : Finset (Set (Path A)), S.card * tolerance t ≤ census T W ∧
      ∀ y ∈ rich r norm T μ u j k t,
        (readings r norm T).within x y (W*period j) →
        dist (Past.observed r norm u x) (Past.observed r norm u y) ≤ 2*period (j+k) →
        ((readings r norm T).cell 0 (j+k)).atPoint y ∈ S := by
  obtain ⟨C,coarse,mc,cc⟩ := Angles.spatial_cells (readings r norm T) j W x
  obtain ⟨P,proj,mp,cp⟩ := projected_neighbors r norm u (j+k) x
  let R := (C ×ˢ P).image (fun d => d.1 ∩ d.2)
  let f := Angles.children μ ((readings r norm T).cell 0 (j+k)) t
  have size : R.card ≤ census T W :=
    Finset.card_image_le.trans (by rw [Finset.card_product]; exact Nat.mul_le_mul coarse proj)
  refine ⟨R.biUnion f,?_,?_⟩
  · have a (H) (hH : H ∈ R) : (f H).card * tolerance t ≤ 1 := by
      obtain ⟨⟨c,p⟩,hc,rfl⟩ := Finset.mem_image.mp hH
      obtain ⟨a,b⟩ := Finset.mem_product.mp hc
      exact Angles.child_count μ _ t _ ((mc c a).inter (mp p b))
    exact (Angles.list_cost _ _ (tolerance_pos t).le a).trans (by rw [mul_one]; exact_mod_cast size)
  intro y hy a b
  refine Finset.mem_biUnion.mpr ⟨_,?_,Angles.heavy_child hy⟩
  exact Finset.mem_image.mpr ⟨(((readings r norm T).cell 0 j).atPoint y,(actualGrid r norm (j+k) u).atPoint y),
    Finset.mem_product.mpr ⟨cc y a,cp y b⟩,rfl⟩

end Porosity
end CutOverlaps.Dictionary.MetricCode
end

/-! A line of mesh-separated translates remains in a fixed projected
tube and visits a given fine cell at most once. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Porosity
open Windows
variable {K : Type*} [Fintype K] {z x y w : Space K} {i l j k W : ℕ}

def orbit (z x : Space K) (i : ℕ) := x + (i:ℝ) • z

theorem axis (hz : z ≠ 0) :
    ∃ u : Mode K, u.val ≠ 0 ∧ ∀ x i, Packet.view u (orbit z x i) = Packet.view u x := by
  let u : Mode K := ⟨NormedSpace.normalize z,Or.inr (NormedSpace.norm_normalize hz)⟩
  have one : ‖u.val‖ = 1 := NormedSpace.norm_normalize hz
  have line : ‖z‖ • u.val = z := NormedSpace.norm_smul_normalize z
  refine ⟨u,?_,?_⟩
  · exact fun h => by rw [h,norm_zero] at one; exact zero_ne_one one
  intro x i
  have c : orbit z x i = x + ((i:ℝ)*‖z‖) • u.val := by
    rw [orbit,mul_smul,line]
  rw [c,Packet.view,Packet.view,project,project,inner_add_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,one,one_pow,mul_one,add_smul]
  abel

theorem orbit_dist (z x : Space K) (i l : ℕ) :
    dist (orbit z x i) (orbit z x l) = |(i:ℝ)-l| * ‖z‖ := by
  rw [orbit,orbit,dist_add_left,dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs]

theorem orbit_unique {a : ℝ} (step : 4*a < ‖z‖)
    (first : dist (orbit z x i) y ≤ a) (second : dist (orbit z x l) w ≤ a)
    (same : dist y w ≤ 2*a) : i = l := by
  by_contra ne
  have sep : (1:ℝ) ≤ |(i:ℝ)-l| := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · have d : (i:ℝ)+1 ≤ l := by exact_mod_cast lt
      linarith only [d,neg_le_abs ((i:ℝ)-l)]
    have d : (l:ℝ)+1 ≤ i := by exact_mod_cast gt
    linarith only [d,le_abs_self ((i:ℝ)-l)]
  have far := mul_le_mul_of_nonneg_right sep (norm_nonneg z)
  rw [←orbit_dist z x,one_mul] at far
  rw [dist_comm] at second
  linarith only [far,step,first,second,same,dist_triangle4 (orbit z x i) y w (orbit z x l)]

theorem orbit_span (room : ‖z‖ ≤ (W:ℝ) * period (j+k)) (late : i < 2^k)
    (near : dist (orbit z x i) y ≤ period (j+k)) :
    dist x y ≤ ((W+1:ℕ):ℝ) * period j := by
  have a : dist x (orbit z x i) ≤ W*period j := by
    rw [orbit,dist_self_add_right,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg i)]
    refine le_trans (mul_le_mul (show (i:ℝ) ≤ (2:ℝ)^k by exact_mod_cast late.le) room
      (norm_nonneg z) (by positivity)) ?_
    rw [Angles.period_add]
    exact le_of_eq (by
      calc
       _ = (W:ℝ) * period j * ((2:ℝ)^k*period k) := by ring
       _ = _ := by rw [TestGeometry.cancel_period,mul_one])
  have b : period (j+k) ≤ period j := tolerance_anti (Nat.cast_le.mpr (Nat.le_add_right j k))
  push_cast
  linarith only [a,near,b,dist_triangle x (orbit z x i) y]

end Porosity
end CutOverlaps.Dictionary.MetricCode
end

/-! Along any orbit at most a fixed number of lists are consulted.
Each visit to the thickened heavy set consumes a distinct fine cell. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Porosity
open Windows
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

variable {k j m : ℕ} {D δ ρ ε γ : ℝ} {H : Set (Path A)}
variable {T : Finset (Axis K)}
variable (h : detects T)
variable (μ : Measure (Path A)) [IsProbabilityMeasure μ]

def visits (E : Set (Path A)) (x : Path A) (z : Space K) (j k : ℕ) :=
  (Finset.range (2^k)).filter (fun i => ∃ y ∈ E,
    dist (orbit z (Natural.code r norm x) i) (Natural.code r norm y) ≤ period (j+k))

include h in
theorem visit_count {z : Space K} {u : Mode K} {W : ℕ}
    (step : 4*period (j+k) < ‖z‖) (room : ‖z‖ ≤ (W:ℝ) * period (j+k))
    (line : ∀ x i, Packet.view u (orbit z x i) = Packet.view u x)
    (t : ℝ) (x : Path A) :
    (visits r norm (rich r norm T μ u j k t) x z j k).card * tolerance t ≤ census T (W+1) := by
  let E := rich r norm T μ u j k t
  let Y := Natural.code r norm
  let F := (readings r norm T).cell 0 (j+k)
  let hits := visits r norm E x z j k
  obtain ⟨S,cost,all⟩ := tube r norm μ T u j k (W+1) t x
  have anchor (i : ↥hits) : ∃ y, F.atPoint y ∈ S ∧ dist (orbit z (Y x) i) (Y y) ≤ period (j+k) := by
    obtain ⟨hi,y,hy,near⟩ := Finset.mem_filter.mp i.property
    refine ⟨y,all y hy ?_ ?_,near⟩
    · intro a
      exact ((MetricCode.view r norm h).upper x y a).trans
        (orbit_span room (Finset.mem_range.mp hi) near)
    change dist (Packet.view u (Y x)) (Packet.view u (Y y)) ≤ _
    rw [←line (Y x) i]
    exact (view_dist _ _ _).trans (mul_le_mul_of_nonneg_left near (by norm_num))
  choose y cover close using anchor
  let read : ↥hits → ↥S := fun i => ⟨F.atPoint (y i),cover i⟩
  have inj : Function.Injective read := by
    intro i l eq
    have common : F.atPoint (y i) = F.atPoint (y l) := congrArg Subtype.val eq
    have hit : y l ∈ F.atPoint (y i) := by rw [common]; exact F.mem _
    exact Subtype.ext (orbit_unique step (close i) (close l) (width_atlas r norm h hit))
  have le : hits.card ≤ S.card := by simpa using Fintype.card_le_of_injective read inj
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (tolerance_pos t).le).trans cost

end Porosity
end CutOverlaps.Dictionary.MetricCode
end

/-! Bounded unit-range tests with Lipschitz constant the reciprocal
of the fine mesh. Their expectations are computed on the true point. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Porosity
open Windows

structure Test (K : Type*) [Fintype K] (d : ℕ) where
  value : Space K → ℝ
  range : ∀ x, value x ∈ Set.Icc 0 1
  close : ∀ x y, |value x - value y| ≤ (2:ℝ)^d * dist x y

variable {K : Type*} [Fintype K] {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → Space K} {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem Test.continuous (f : Test K d) : Continuous f.value := by
  have lip : LipschitzWith (2^d) f.value := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq]
    push_cast
    exact f.close x y
  exact lip.continuous

theorem Test.integrable (f : Test K d) (μ : Measure Ω) [IsFiniteMeasure μ] (my : Measurable Y) :
    Integrable (fun x => f.value (Y x)) μ := by
  apply Integrable.of_bound (f.continuous.measurable.comp my).aestronglyMeasurable 1
  exact ae_of_all _ fun x => (Real.norm_of_nonneg (f.range (Y x)).1).le.trans (f.range _).2

def Test.offset (f : Test K d) (z : Space K) : Test K d where
  value x := f.value (x+z)
  range x := f.range _
  close x y := by simpa only [dist_add_right] using f.close (x+z) (y+z)

def bump (d : ℕ) (S : Set (Space K)) : Test K d where
  value x := max 0 (1 - (2:ℝ)^d * Metric.infDist x S)
  range x := ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _
    (mul_nonneg (by positivity) Metric.infDist_nonneg))⟩
  close x y := by
    have a := mul_le_mul_of_nonneg_left
      (Metric.infDist_le_infDist_add_dist (x:=x) (y:=y) (s:=S))
      (show 0 ≤ (2:ℝ)^d by positivity)
    have b := mul_le_mul_of_nonneg_left
      (Metric.infDist_le_infDist_add_dist (x:=y) (y:=x) (s:=S))
      (show 0 ≤ (2:ℝ)^d by positivity)
    rw [dist_comm] at b
    have nn := mul_nonneg (show 0 ≤ (2:ℝ)^d by positivity) (dist_nonneg (x:=x) (y:=y))
    apply abs_le.mpr
    constructor <;> simp only [max_def] <;> split_ifs <;> linarith

theorem bump_large {x : Space K} {S : Set (Space K)} (hit : x ∈ S) :
    (bump d S).value x = 1 := by simp [bump,Metric.infDist_zero_of_mem hit]

theorem bump_hit {x : Space K} {S : Set (Space K)} (live : S.Nonempty)
    (hit : 0 < (bump d S).value x) : ∃ y ∈ S, dist x y < period d := by
  apply (Metric.infDist_lt_iff live).mp
  have near : 0 < 1-(2:ℝ)^d * Metric.infDist x S :=
    (lt_max_iff.mp hit).resolve_left (lt_irrefl _)
  exact lt_of_mul_lt_mul_left (by rw [TestGeometry.cancel_period]; linarith only [near])
    (by positivity : 0 ≤ (2:ℝ)^d)

end Porosity
end CutOverlaps.Dictionary.MetricCode
end

/-! A law nearly invariant in all bounded tests would force any positive
test to have comparable mass at every iterate of a finite orbit. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Porosity
open Windows
variable {K : Type*} [Fintype K] {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → Space K} {μ : Measure Ω}

def flat (μ : Measure Ω) (Y : Ω → Space K) (d : ℕ) (z : Space K) (ε : ℝ) :=
  ∀ f : Test K d, (∫ x, f.value (Y x) ∂μ) ≤ (∫ x, f.value (Y x + z) ∂μ) + ε

variable {z : Space K} {ε ρ : ℝ}

theorem iterate (h : flat μ Y d z ε) (f : Test K d) (i : ℕ) :
    (∫ x, f.value (Y x) ∂μ) ≤ (∫ x, f.value (orbit z (Y x) i) ∂μ) + i*ε := by
  induction i with
  | zero => simp [orbit]
  | succ i ih =>
    have a := h (f.offset ((i:ℝ) • z))
    change (∫ x, f.value (Y x + (i:ℝ) • z) ∂μ) ≤
      (∫ x, f.value (Y x + z + (i:ℝ) • z) ∂μ) + ε at a
    have eq (x) : orbit z (Y x) (i+1) = Y x + z + (i:ℝ) • z := by
      rw [orbit,Nat.cast_succ,add_smul,one_smul]
      abel
    simp only [eq,Nat.cast_succ]
    unfold orbit at ih
    linarith only [ih,a]

theorem iterate_stride (h : flat μ Y d z ε) (f : Test K d) (m i : ℕ) :
    (∫ x, f.value (Y x) ∂μ) ≤ (∫ x, f.value (orbit ((m:ℝ) • z) (Y x) i) ∂μ) + (i*m:ℕ)*ε := by
  have a := iterate h f (i*m)
  simpa only [orbit,Nat.cast_mul,mul_smul] using a

variable [IsProbabilityMeasure μ]

theorem bump_integral (my : Measurable Y) {E : Set Ω} (me : MeasurableSet E) (d : ℕ) :
    μ.real E ≤ ∫ x, (bump d (Y '' E)).value (Y x) ∂μ := by
  rw [←bit_mean μ me]
  refine integral_mono (bit_integrable μ me) ((bump d _).integrable μ my) fun x => ?_
  by_cases hx : x ∈ E
  · rw [bit,Set.indicator_of_mem hx,bump_large (Set.mem_image_of_mem Y hx)]
    exact le_rfl
  rw [bit,Set.indicator_of_notMem hx]
  exact ((bump d _).range _).1

theorem obstruction (my : Measurable Y) {N m : ℕ}
    (pe : 0 ≤ ε) (budget : ((N:ℝ)*m)*ε ≤ ρ/2)
    (f : Test K d) (large : ρ ≤ ∫ x, f.value (Y x) ∂μ)
    {B : ℝ} (small : B < N * (ρ/2))
    (sparse : ∀ x, ∑ i ∈ Finset.range N, f.value (orbit ((m:ℝ) • z) (Y x) i) ≤ B) :
    ¬ flat μ Y d z ε := by
  intro h
  have it (i : ℕ) (_ : i ∈ Finset.range N) :
      Integrable (fun x => f.value (orbit ((m:ℝ) • z) (Y x) i)) μ :=
    f.integrable μ (my.add measurable_const)
  have a := integral_mono (integrable_finset_sum _ it) (integrable_const B) sparse
  rw [integral_finset_sum _ it,integral_const,probReal_univ,one_smul] at a
  suffices N * (ρ/2) ≤ B from small.not_ge this
  rw [show (N:ℝ)*(ρ/2) = ∑ _ ∈ Finset.range N, ρ/2 by simp]
  refine le_trans (Finset.sum_le_sum ?_) a
  intro i hi
  have cheap : ((i*m:ℕ):ℝ)*ε ≤ ρ/2 := by
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.mem_range.mp hi).le) (Nat.cast_nonneg m)) pe).trans budget
  linarith only [large,iterate_stride h f m i,cheap]

end Porosity
end CutOverlaps.Dictionary.MetricCode
end

/-! Project away the displacement direction. Each heavy fibre has few
eligible fine cells, yet together these cells carry positive mass. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Porosity
open Windows
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

variable {k j m : ℕ} {D δ ρ ε γ : ℝ} {H : Set (Path A)}
variable {T : Finset (Axis K)}
variable (h : detects T)
variable (μ : Measure (Path A)) [IsProbabilityMeasure μ]

include h in
theorem bump_count {z : Space K} {u : Mode K} {W : ℕ}
    (step : 4*period (j+k) < ‖z‖) (room : ‖z‖ ≤ (W:ℝ) * period (j+k))
    (line : ∀ x i, Packet.view u (orbit z x i) = Packet.view u x)
    (t : ℝ) (live : (rich r norm T μ u j k t).Nonempty) (x : Path A) :
    ∑ i ∈ Finset.range (2^k),
      (bump (j+k) (Natural.code r norm '' rich r norm T μ u j k t)).value
        (orbit z (Natural.code r norm x) i) ≤ census T (W+1) / tolerance t := by
  let E := rich r norm T μ u j k t
  let Y := Natural.code r norm
  let g := bump (j+k) (Y '' E)
  have le := (le_div_iff₀ (tolerance_pos t)).mpr (visit_count r norm h μ step room line t x)
  refine le_trans ?_ le
  rw [show ((visits r norm E x z j k).card:ℝ) =
    ∑ _ ∈ visits r norm E x z j k, (1:ℝ) by simp,visits,Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · exact (g.range _).2
  rename_i miss
  apply le_of_not_gt
  intro hit
  obtain ⟨_,⟨y,hy,rfl⟩,near⟩ := (bump_hit (live.image Y) hit)
  exact miss ⟨y,hy,near.le⟩

include h in
theorem not_flat {z : Space K} {W a : ℕ}
    (step : 4*period (j+k) < ‖(a:ℝ) • z‖)
    (room : ‖(a:ℝ) • z‖ ≤ (W:ℝ) * period (j+k))
    (pc : 0 < ρ) (lc : ρ < 1) (pk : 0 < k) (pe : 0 ≤ ε)
    (budget : ((2:ℝ)^k*a)*ε ≤ ρ/2)
    (small : census T (W+1) / tolerance ((1-ρ)*k) < (2:ℝ)^k * (ρ/2))
    (thin : fibreEntropy r norm T j k ρ μ) : ¬ flat μ (Natural.code r norm) (j+k) z ε := by
  have big := (mul_pos (show (0:ℝ)<4 by norm_num) (period_pos _)).trans step
  obtain ⟨u,hu,line⟩ := axis (norm_pos_iff.mp big)
  let t := (1-ρ)*k
  let E := rich r norm T μ u j k t
  let Y := Natural.code r norm
  have mt : 0 < t := mul_pos (sub_pos.mpr lc) (Nat.cast_pos.mpr pk)
  have mass : ρ ≤ μ.real E := Angles.many_heavy mt (thin u hu)
  have live : E.Nonempty := by
    by_contra! miss
    rw [miss,measureReal_empty] at mass
    exact pc.not_ge mass
  have large := mass.trans (bump_integral (Natural.measurable r norm) (Angles.heavy_measurable _ _ _ _) (j+k))
  apply obstruction (Natural.measurable r norm) (N:=2^k) (m:=a) pe _ _ large _
    (bump_count r norm h μ step room line t live)
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using budget
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using small

end Porosity
end CutOverlaps.Dictionary.MetricCode
end

/-! A fixed integer stride separates successive hits. The cost of all
available lists is eventually below half the guaranteed mass. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Porosity
open Windows

theorem few {ρ : ℝ} (pc : 0 < ρ) (B : ℝ) :
    ∀ᶠ k : ℕ in atTop, B / tolerance ((1-ρ)*k) < (2:ℝ)^k * (ρ/2) := by
  have below : tolerance ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos pc)
  have decay : Tendsto (fun k : ℕ => B * tolerance ρ ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (tolerance_pos ρ).le below).const_mul B
  filter_upwards [decay.eventually_lt_const (half_pos pc)] with k cheap
  rw [div_lt_iff₀ (tolerance_pos _)]
  apply lt_of_mul_lt_mul_right _ (tolerance_pos (k*ρ)).le
  rw [Angles.tolerance_power] at *
  refine cheap.trans_eq ?_
  calc
    _ = ρ/2*((2:ℝ)^k * period k) := by rw [TestGeometry.cancel_period,mul_one]
    _ = _ := by
      rw [←Angles.tolerance_power,←mul_assoc]
      have eq : period k = tolerance ((1-ρ)*k) * tolerance (k*ρ) := by
        rw [←Grid.tolerance_add,period]
        congr 1
        ring
      rw [eq]
      ring

variable {K : Type*} [Fintype K] {m M : ℝ}

theorem stride (pm : 0 < m) (M : ℝ) :
    ∃ a W : ℕ, 0 < a ∧ ∀ (d : ℕ) (z : Space K),
      ‖z‖ ∈ Icc (m * period d) (M * period d) →
      4 * period d < ‖(a:ℝ) • z‖ ∧ ‖(a:ℝ) • z‖ ≤ (W:ℝ) * period d := by
  obtain ⟨a,ha⟩ := exists_nat_gt (4/m)
  have live : 0 < (a:ℝ) := (div_pos (by norm_num) pm).trans ha
  refine ⟨a,⌈(a:ℝ)*M⌉₊,Nat.cast_pos.mp live,?_⟩
  intro d z hz
  rw [norm_smul,Real.norm_of_nonneg live.le]
  constructor
  · have b := mul_lt_mul_of_pos_right ((div_lt_iff₀ pm).mp ha) (period_pos d)
    rw [mul_assoc] at b
    exact b.trans_le (mul_le_mul_of_nonneg_left hz.1 live.le)
  refine (mul_le_mul_of_nonneg_left hz.2 live.le).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (period_pos d).le

end Porosity
end CutOverlaps.Dictionary.MetricCode
end

/-! On all sufficiently fine meshes, all but a uniformly small set of
pasts detect every translation in a prescribed mesh annulus. The loss
and the starting depth are independent of the retained past length. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Porosity
open Windows
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)

variable {k j m : ℕ} {D δ ρ ε γ : ℝ} {H : Set (Path A)}
variable {T : Finset (Axis K)} (h : detects T)

def detectable (m M ε : ℝ) (d L : ℕ) (G : Set (Path A)) :=
  ∀ x ∉ G,
    let H := (Grid.past A L).atPoint x
    0 < p.law.real H ∧ ∀ z : Space K, ‖z‖ ∈ Icc (m * period d) (M * period d) →
      ¬ flat (ProbabilityTheory.cond p.law H) (Natural.code r norm) d z ε

include h in
theorem uniform (profile : Windows.Uniform r norm p T D δ) (pd : 0 < δ)
    {m M : ℝ} (pm : 0 < m) (pg : 0 < γ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ d : ℕ in atTop, ∀ L : ℕ,
      ∃ G, MeasurableSet G ∧ p.law.real G ≤ γ ∧ detectable r norm p m M ε d L G := by
  let ρ := min (δ/2) (1/2)
  have pc : 0 < ρ := lt_min (half_pos pd) (by norm_num)
  have lc : ρ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have le : 2*ρ ≤ δ := by linarith only [show ρ ≤ δ/2 from min_le_left _ _]
  obtain ⟨a,W,pa,fit⟩ := stride (K:=K) pm M
  obtain ⟨k,thin,small,pk⟩ := ((many r norm p h profile pc le pg).and
    ((few pc (census T (W+1))).and (eventually_gt_atTop 0))).exists
  let ε := (ρ/2)/((2:ℝ)^k*a)
  have pe : 0 < ε := by unfold ε; positivity
  have budget : ((2:ℝ)^k*a)*ε ≤ ρ/2 := by
    unfold ε
    rw [mul_div_cancel₀ _ (by positivity)]
  refine ⟨ε,pe,?_⟩
  filter_upwards [eventually_ge_atTop k] with d hd L
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm k j]
  obtain ⟨G,mg,cheap,valid⟩ := thin j L
  refine ⟨G,mg,cheap,?_⟩
  intro x hx
  obtain ⟨live,law⟩ := valid x hx
  let H := (Grid.past A L).atPoint x
  have nz : p.law H ≠ 0 := fun h0 => live.ne' (by change p.law.real H = 0; simp [measureReal_def,h0])
  letI := ProbabilityTheory.cond_isProbabilityMeasure nz
  refine ⟨live,fun z hz => ?_⟩
  obtain ⟨step,room⟩ := fit _ z hz
  exact not_flat r norm h _ step room pc lc pk pe.le budget small law

theorem of_strict (hp : p.Positive)
    (gap : 1 ≤ dim r norm p → imageGap (Natural.image r norm p) s (dim r norm p))
    {m M : ℝ} (pm : 0 < m) (pg : 0 < γ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ d : ℕ in atTop, ∀ L : ℕ,
      ∃ G, MeasurableSet G ∧ p.law.real G ≤ γ ∧ detectable r norm p m M ε d L G := by
  obtain ⟨T,h⟩ := finite_directions K
  obtain ⟨δ,pd,full⟩ := Windows.of_strict r norm p h hp gap
  exact uniform r norm p h full pd pm pg

end Porosity
end CutOverlaps.Dictionary.MetricCode
end
