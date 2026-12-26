import CutOverlaps.HistoryComplexHull
import CutOverlaps.HistoryDiskGeometry
import CutOverlaps.SegmentPropagation

/-! An integer loss D in propagation of dyadic estimates gives the exact
exponent 1/D. Apply the estimate to every power of the holomorphic
function, so the rounding factor disappears. -/

noncomputable section
open Set Metric Filter Topology
open scoped Classical
namespace CutOverlaps.Reach
open Zeros

variable {U V I J L : Set ℂ} {u z : ℂ} {f : ℂ → ℂ} {σ c r M ε : ℝ} {m n a : ℕ}

theorem first_scale {x : ℝ} (hx : 0 < x) (small : x ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ 1 ≤ (2:ℝ)^n * x ∧ (2:ℝ)^n * x ≤ 2 := by
  obtain ⟨b,hb⟩ := Segment.to_dyadic (1/x)
  have fit : ∃ i : ℕ, 1 ≤ (2:ℝ)^(i+1) * x := by
    refine ⟨b,(div_le_iff₀ hx).mp (hb.trans ?_)⟩
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ b)
  let d := Nat.find fit
  refine ⟨d+1,Nat.succ_pos _,Nat.find_spec fit,?_⟩
  have before : (2:ℝ)^d * x ≤ 1 := by
    rcases d.eq_zero_or_pos with h|h
    · rwa [h,pow_zero,one_mul]
    have e := Nat.find_min fit (show d-1 < d by omega)
    rw [Nat.sub_add_cancel h] at e
    exact (lt_of_not_ge e).le
  rw [pow_succ]
  linarith only [before]

theorem remove_rounding {x y : ℝ} {D : ℕ} (hd : 0 < D)
    (hx : 0 ≤ x) (small : x ≤ 1) (hy : 0 ≤ y)
    (step : ∀ k n : ℕ, 0 < n → 1 ≤ (2:ℝ)^n * x^k →
      1 ≤ (2:ℝ)^(n*D) * y^k) :
    x ≤ y ^ (D:ℝ)⁻¹ := by
  rcases hx.eq_or_lt with eq|px
  · rw [←eq]
    exact Real.rpow_nonneg hy _
  have pay (k : ℕ) : (x^D)^k ≤ (2:ℝ)^D * y^k := by
    obtain ⟨n,pn,lo,hi⟩ := first_scale (pow_pos px k) (pow_le_one₀ hx small)
    have large := step k n pn lo
    calc
      _ = (x^k)^D := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
      _ ≤ ((2:ℝ)^(n*D) * y^k)*(x^k)^D := le_mul_of_one_le_left (by positivity) large
      _ = ((2:ℝ)^n*x^k)^D * y^k := by rw [pow_mul,mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hi _) (by positivity)
  have py : 0 < y := by
    by_contra! h
    have e := pay 1
    rw [le_antisymm h hy,pow_one,pow_one,mul_zero] at e
    exact (pow_pos px D).not_ge e
  have bound : x^D ≤ y := by
    by_contra! h
    have p := (one_lt_div py).mpr h
    obtain ⟨k,large⟩ := ((tendsto_pow_atTop_atTop_of_one_lt p).eventually
      (eventually_gt_atTop ((2:ℝ)^D))).exists
    rw [div_pow] at large
    exact large.not_ge ((div_le_iff₀ (pow_pos py k)).mpr (pay k))
  exact (Real.pow_rpow_inv_natCast hx hd.ne').symm.trans_le
    (Real.rpow_le_rpow (by positivity) bound (by positivity))

end CutOverlaps.Reach
end

/-! Testing on a horizontal segment of length c σ^m costs linearly in m+1.
A translation lets us reuse the same real polynomial estimate at every centre. -/

noncomputable section
open Set Metric Filter Topology
open scoped Classical
namespace CutOverlaps.Reach
open Zeros

variable {U V I J L : Set ℂ} {u z : ℂ} {f : ℂ → ℂ} {σ c r M ε : ℝ} {m n a : ℕ}

theorem prices (hr : 0 < r) (hc : 0 < c) (hs : 0 < σ) (small : σ ≤ 1) :
    ∃ b : ℕ, ∀ m : ℕ, ∃ δ ∈ Ioc (0:ℝ) r, δ ≤ c*σ^m ∧
      Segment.cost δ ≤ (2:ℝ)^(b*(m+1)) := by
  let d := min c r
  have hd : 0 < d := lt_min hc hr
  obtain ⟨b,h⟩ := Segment.to_dyadic (max (Segment.cost d) σ⁻¹)
  refine ⟨b,fun m => ⟨d*σ^m,⟨by positivity,?_⟩,?_,?_⟩⟩
  · exact (mul_le_of_le_one_right hd.le (pow_le_one₀ hs.le small)).trans (min_le_right _ _)
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  calc
    _ = Segment.cost d * (σ⁻¹)^m := by
      rw [Segment.cost,Segment.cost,inv_pow]
      field_simp
    _ ≤ (2:ℝ)^b * ((2:ℝ)^b)^m := mul_le_mul ((le_max_left _ _).trans h)
      (pow_le_pow_left₀ (by positivity) ((le_max_right _ _).trans h) _)
      (by positivity) (by positivity)
    _ = _ := by rw [pow_mul,pow_succ,mul_comm]

theorem shifted {δ : ℝ} {l : ℕ} (hr : 0 < r) (small : 8*r ≤ 1)
    (room : closedBall u (33*r) ⊆ V) (bd : Bounded V f 1)
    (pn : 0 < n) (peak : Peak f 1 r u n)
    (pos : δ ∈ Ioc (0:ℝ) r) (price : Segment.cost δ ≤ (2:ℝ)^l) :
    ∃ t ∈ Icc (0:ℝ) δ, 1 ≤ (2:ℝ)^((2*l+5)*n)*‖f (u + (t:ℂ))‖ := by
  let T : ℂ → ℂ := fun z => u + z
  let W := T ⁻¹' V
  have sub : closedBall ((0:ℝ):ℂ) (33*r) ⊆ W := by
    intro x hx
    change u + x ∈ V
    apply room
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    simpa only [mem_closedBall,Complex.ofReal_zero,dist_zero_right] using hx
  have fit : Bounded W (f ∘ T) 1 :=
    ⟨one_pos,bd.smooth.comp (show DifferentiableOn ℂ T W by unfold T; fun_prop)
      (fun _ h => h),fun _ h => bd.bound _ h⟩
  have near : Peak (f ∘ T) 1 r ((0:ℝ):ℂ) n := by
    obtain ⟨w,hw,large⟩ := peak
    refine ⟨w-u,?_,?_⟩
    · rwa [mem_closedBall,Complex.ofReal_zero,dist_zero_right,←dist_eq_norm]
    · simpa only [Function.comp_apply,T,add_sub_cancel] using large
  obtain ⟨t,ht,a⟩ := Segment.real_peak hr small sub fit pn near pos price
  exact ⟨t,by simpa only [zero_add] using ht,a⟩

end CutOverlaps.Reach
end

/-! Uniform propagation from any horizontal segment starting in a compact
subset of the domain. One exponent works at every point of the target. -/

noncomputable section
open Set Metric Filter Topology
open scoped Classical
namespace CutOverlaps.Reach
open Zeros

variable {U V I J L : Set ℂ} {u z : ℂ} {f : ℂ → ℂ} {σ c r M ε : ℝ} {m n a : ℕ}

theorem exponent (b m n a : ℕ) :
    (2*(b*(m+1))+5) * (a*n) ≤ n * ((2*b+5)*a*(m+1)) := by
  calc
    _ ≤ ((2*b+5)*(m+1)) * (a*n) :=
      Nat.mul_le_mul_right _ (by nlinarith only [Nat.zero_le m])
    _ = _ := by ring

theorem precision {Y : Finset U} {b : ℕ} (h : Layout U V r a Y)
    (hz : z ∈ U) (hu : u ∈ U) (bd : Bounded V f 1)
    (pn : 0 < n) (big : 1 ≤ (2:ℝ)^n * ‖f z‖)
    {δ : ℝ} (pos : δ ∈ Ioc (0:ℝ) r) (price : Segment.cost δ ≤ (2:ℝ)^(b*(m+1)))
    (tiny : ∀ t ∈ Icc (0:ℝ) δ, ‖f (u + (t:ℂ))‖ ≤ ε) :
    1 ≤ (2:ℝ)^(n * ((2*b+5)*a*(m+1))) * ε := by
  have seed : Peak f 1 r z n := ⟨z,mem_closedBall_self h.radius.le,big⟩
  have at_u := (h.transfer _ hz _ hu).forward _ _ bd _ pn seed
  obtain ⟨t,ht,hi⟩ := shifted h.radius h.small (h.room _ hu) bd
    (Nat.mul_pos h.cost pn) at_u pos price
  exact hi.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) (exponent b m n a))
    (tiny _ ht) (norm_nonneg _) (by positivity))

theorem bounded_pow (bd : Bounded V f 1) (k : ℕ) : Bounded V (f ^ k) 1 := by
  refine ⟨one_pos,bd.smooth.pow k,fun z hz => ?_⟩
  rw [Pi.pow_apply,norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (bd.bound _ hz)

def supNorm (S : Set ℂ) (f : ℂ → ℂ) := sSup ((fun z => ‖f z‖) '' S)

theorem supNorm_nonneg (S : Set ℂ) (f : ℂ → ℂ) : 0 ≤ supNorm S f :=
  Real.sSup_nonneg (by rintro _ ⟨z,_,rfl⟩; exact norm_nonneg _)

theorem pointwise {S : Set ℂ} (bd : Bounded V f 1) (sub : S ⊆ V)
    (h : z ∈ S) : ‖f z‖ ≤ supNorm S f := by
  refine le_csSup ⟨1,?_⟩ (mem_image_of_mem _ h)
  rintro _ ⟨x,hx,rfl⟩
  exact bd.bound _ (sub hx)

theorem horizontal (op : IsOpen V) (conn : IsConnected V)
    (compact : IsCompact I) (inside : I ⊆ V) (target : IsCompact L) (inner : L ⊆ V)
    (hc : 0 < c) (hs : 0 < σ) (small : σ ≤ 1) :
    ∃ d > (0:ℝ), ∀ (m : ℕ) (u : ℂ), u ∈ I → ∀ S ⊆ V,
      (∀ t ∈ Icc (0:ℝ) (c*σ^m), u + (t:ℂ) ∈ S) →
      ∀ f : ℂ → ℂ, Bounded V f 1 → supNorm L f ≤ (supNorm S f) ^ (d / (m+1)) := by
  obtain ⟨T,ct,kt,inT,sub⟩ :=
    History.compact_hull op conn (compact.union target) (union_subset inside inner)
  obtain ⟨r,a,Y,h⟩ := layout ct kt.isPreconnected kt.nonempty (by rwa [op.interior_eq])
  obtain ⟨b,rate⟩ := prices h.radius hc hs small
  let D := (2*b+5)*a
  have pd : 0 < D := Nat.mul_pos (by omega) h.cost
  refine ⟨(D:ℝ)⁻¹,by positivity,?_⟩
  intro m u hu S s seg f bd
  obtain ⟨δ,pδ,e,price⟩ := rate m
  have hS := supNorm_nonneg S f
  refine Real.sSup_le ?_ (Real.rpow_nonneg hS _)
  rintro _ ⟨z,hz,rfl⟩
  have eD : (D:ℝ)⁻¹ / (m+1) = ((↑(D*(m+1)) : ℝ))⁻¹ := by
    push_cast
    rw [div_eq_mul_inv,mul_inv]
  rw [eD]
  refine remove_rounding (Nat.mul_pos pd (Nat.succ_pos m)) (norm_nonneg _)
    (bd.bound z (inner hz)) hS ?_
  intro k n pn big
  have zT : z ∈ T := interior_subset (sub (Or.inr hz))
  have uT : u ∈ T := interior_subset (sub (Or.inl hu))
  refine precision h zT uT (bounded_pow bd k) pn ?_ pδ price ?_
  · rwa [Pi.pow_apply,norm_pow]
  intro t ht
  rw [Pi.pow_apply,norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (pointwise bd s (seg t (Icc_subset_Icc_right e ht))) k

end CutOverlaps.Reach
end

/-! Continuation from every real subinterval, or from a disk with a moving
centre. The target need not meet the source and can be disconnected. -/

noncomputable section
open Set Metric Filter Topology
open scoped Classical
namespace CutOverlaps.Reach
open Zeros

variable {U V I J L : Set ℂ} {u z : ℂ} {f : ℂ → ℂ} {σ c r M ε : ℝ} {m n a : ℕ}

/-- Equation line:eq:continue-once. Both endpoints of the short interval may vary. -/
theorem continue_once (op : IsOpen V) (conn : IsConnected V)
    {B : Set ℝ} (compact : IsCompact B) (inside : Complex.ofReal '' B ⊆ V)
    (target : IsCompact L) (inner : L ⊆ V) (hs : 0 < σ) (small : σ ≤ 1) :
    ∃ d > (0:ℝ), ∀ m : ℕ, ∀ a b : ℝ, Icc a b ⊆ B → σ^m ≤ b-a →
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f V → (∀ z ∈ V, ‖f z‖ ≤ 1) →
        supNorm L f ≤ (supNorm (Complex.ofReal '' Icc a b) f) ^ (d / (m+1)) := by
  obtain ⟨d,pd,all⟩ := horizontal op conn (compact.image Complex.continuous_ofReal)
    inside target inner one_pos hs small
  refine ⟨d,pd,?_⟩
  intro m a b ab len f hol bd
  have ha : (a:ℂ) ∈ Complex.ofReal '' B := by
    have live := pow_pos hs m
    exact mem_image_of_mem _ (ab (left_mem_Icc.mpr (by linarith)))
  refine all m _ ha _ ((image_mono ab).trans inside) ?_ f ⟨one_pos,hol,bd⟩
  intro t ht
  rw [one_mul] at ht
  exact ⟨a+t,⟨le_add_of_nonneg_right ht.1,by linarith only [ht.2,len]⟩,Complex.ofReal_add _ _⟩

theorem from_disk (op : IsOpen V) (conn : IsConnected V)
    (compact : IsCompact I) (inside : I ⊆ V) (target : IsCompact L) (inner : L ⊆ V)
    (hc : 0 < c) (hs : 0 < σ) (small : σ ≤ 1) :
    ∃ d > (0:ℝ), ∀ (m : ℕ) (u : ℂ), u ∈ I → ∀ S ⊆ V, ball u (c*σ^m) ⊆ S →
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f V → (∀ z ∈ V, ‖f z‖ ≤ 1) →
        supNorm L f ≤ (supNorm S f) ^ (d / (m+1)) := by
  obtain ⟨d,pd,all⟩ := horizontal op conn compact inside target inner (half_pos hc) hs small
  refine ⟨d,pd,?_⟩
  intro m u hu S s big f hol bd
  refine all m u hu S s ?_ f ⟨one_pos,hol,bd⟩
  intro t ht
  apply big
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ht.1]
  exact ht.2.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hc) (pow_pos hs _))

end CutOverlaps.Reach
end

/-! Derivative bounds and bounded logarithmic derivative for every physical
word, using a single distortion datum on the enlarged domain. -/

noncomputable section
open Set Metric Filter Topology
open scoped Classical
namespace CutOverlaps.Reach
open Zeros

variable {U V I J L : Set ℂ} {u z : ℂ} {f : ℂ → ℂ} {σ c r M ε : ℝ} {m n a : ℕ}

open History History.Sets Components Distortion RealMultipliers
open MobiusOverlaps.Cuts (Word extend)
variable {A : Type*} {φ : A → ℂ → ℂ} {Ω : Set ℂ} {F : OpenFamily Ω φ}
    {x y : ℂ} {ρ C : ℝ}

def scale (φ : A → ℂ → ℂ) (I : Set ℂ) (w : List A) :=
  supNorm I (deriv (RealMultipliers.word φ w))

theorem data [Fintype A] (p : Nest F I V) : Nonempty (Data φ V) :=
  Distortion.analytic p.sys p.sys.compact Subset.rfl
    (fun i => (p.sys.forward i).mono_right p.sys.sub)
    (fun i => (F.letter i).hol.mono p.inside) p.derivative

variable [Nonempty A] (d : Data φ V)
include d

theorem slopes (w : List A) (hx : x ∈ V) :
    d.C⁻¹ ^ w.length ≤ ‖deriv (RealMultipliers.word φ w) x‖ ∧
    ‖deriv (RealMultipliers.word φ w) x‖ ≤ d.ρ ^ w.length := by
  obtain ⟨v,eq⟩ := one_block φ (w := w) rfl
  rw [←eq]
  refine ⟨?_,d.derivative_upper _ (extend v) hx⟩
  rw [inv_pow,inv_le_iff_one_le_mul₀ (pow_pos (zero_lt_one.trans_le d.big) _)]
  rw [mul_comm]
  exact d.derivative_lower w.length (extend v) hx

theorem ratios (w : List A) (hx : x ∈ V) (hy : y ∈ V) :
    Estimate (deriv (RealMultipliers.word φ w) y) (deriv (RealMultipliers.word φ w) x)
      d.maximum d.loss (dist y x) := by
  obtain ⟨v,eq⟩ := one_block φ (w := w) rfl
  rw [←eq]
  exact d.derivatives _ (extend v) hx hy

theorem positive (w : List A) (hx : x ∈ V) :
    0 < ‖deriv (RealMultipliers.word φ w) x‖ :=
  (pow_pos (inv_pos.mpr (zero_lt_one.trans_le d.big)) _).trans_le (slopes d w hx).1

theorem curvature (w : List A) (hx : x ∈ interior V) :
    ‖deriv (deriv (RealMultipliers.word φ w)) x / deriv (RealMultipliers.word φ w) x‖ ≤
      d.loss := by
  have inV : x ∈ V := interior_subset hx
  rw [norm_div,div_le_iff₀ (positive d w inV)]
  refine norm_deriv_le_of_lip' (mul_nonneg d.loss_nn (norm_nonneg _)) ?_
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
  rw [←dist_eq_norm y x,mul_right_comm]
  exact (ratios d w inV hy).error

end CutOverlaps.Reach
end

/-! Comparison with the supremum of the derivative on the original compact
set, uniformly for two points in the larger domain. -/

noncomputable section
open Set Metric Filter Topology
open scoped Classical
namespace CutOverlaps.Reach
open Zeros

variable {U V I J L : Set ℂ} {u z : ℂ} {f : ℂ → ℂ} {σ c r M ε : ℝ} {m n a : ℕ}

open History History.Sets Components Distortion RealMultipliers
open MobiusOverlaps.Cuts (Word extend)
variable {A : Type*} {φ : A → ℂ → ℂ} {Ω : Set ℂ} {F : OpenFamily Ω φ}
    {x y : ℂ} {ρ C : ℝ}

theorem realizes (p : Nest F I V) (w : List A) :
    ∃ t ∈ I, scale φ I w = ‖deriv (RealMultipliers.word φ w) t‖ := by
  have cont := (((F.hol w).deriv.continuousOn).mono (p.sys.sub.trans p.inside)).norm
  obtain ⟨z,hz,peak⟩ := p.compact.exists_isMaxOn p.conn.nonempty cont
  refine ⟨z,hz,IsGreatest.csSup_eq ⟨mem_image_of_mem _ hz,?_⟩⟩
  rintro _ ⟨t,ht,rfl⟩
  exact peak ht

variable [Nonempty A] (d : Data φ V)
include d

theorem lengths (p : Nest F I V) (w : List A) :
    d.C⁻¹ ^ w.length ≤ scale φ I w ∧ scale φ I w ≤ d.ρ ^ w.length := by
  obtain ⟨t,ht,eq⟩ := realizes p w
  rw [eq]
  exact slopes d w (p.sys.sub ht)

theorem distances (w : List A) (hx : x ∈ V) (hy : y ∈ V) :
    dist (RealMultipliers.word φ w y) (RealMultipliers.word φ w x) ≤
      d.maximum * ‖deriv (RealMultipliers.word φ w) x‖ * dist y x ∧
    ‖deriv (RealMultipliers.word φ w) x‖ * dist y x ≤
      d.maximum * dist (RealMultipliers.word φ w y) (RealMultipliers.word φ w x) := by
  obtain ⟨v,eq⟩ := one_block φ (w := w) rfl
  rw [←eq]
  exact d.bilipschitz _ (extend v) hx hy

theorem compare (p : Nest F I V) (w : List A) (hx : x ∈ V) (hy : y ∈ V) :
    dist (RealMultipliers.word φ w y) (RealMultipliers.word φ w x) ≤
      d.maximum^2 * scale φ I w * dist y x ∧
    scale φ I w * dist y x ≤
      d.maximum^2 * dist (RealMultipliers.word φ w y) (RealMultipliers.word φ w x) := by
  obtain ⟨t,ht,eq⟩ := realizes p w
  rw [eq]
  have h := distances d w hx hy
  have ratios' := ratios d w hx (p.sys.sub ht)
  have hp := zero_le_one.trans d.large
  constructor
  · refine h.1.trans ?_
    rw [sq,mul_assoc _ d.maximum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ratios'.lower hp) dist_nonneg
  · rw [sq,mul_assoc d.maximum]
    exact (mul_le_mul_of_nonneg_right ratios'.upper dist_nonneg).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h.2 hp)

omit [Nonempty A] in
theorem letters (i : A) (hx : x ∈ V) (hy : y ∈ V) :
    d.C⁻¹ * dist y x ≤ dist (φ i y) (φ i x) ∧ dist (φ i y) (φ i x) ≤ d.ρ * dist y x := by
  have h := d.step i x hx y hy
  refine ⟨?_,h.contracts⟩
  rw [←Distortion.distance,mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ dist_nonneg
  rw [inv_le_iff_one_le_mul₀ (zero_lt_one.trans_le d.big),mul_comm]
  exact h.low

end CutOverlaps.Reach
end

/-! On the enlarged domain the derivative supremum controls both secants
and logarithmic derivatives for all words. The constants are chosen
once for the system, including its one-letter bounds. -/

noncomputable section
open Set Metric Filter Topology
open scoped Classical
namespace CutOverlaps.Reach
open Zeros

variable {U V I J L : Set ℂ} {u z : ℂ} {f : ℂ → ℂ} {σ c r M ε : ℝ} {m n a : ℕ}

open History History.Sets Components Distortion RealMultipliers
open MobiusOverlaps.Cuts (Word extend)
variable {A : Type*} {φ : A → ℂ → ℂ} {Ω : Set ℂ} {F : OpenFamily Ω φ}
    {x y : ℂ} {ρ C : ℝ}

structure Geometry (φ : A → ℂ → ℂ) (I U : Set ℂ) (σ ρ C : ℝ) : Prop where
  pos : 0 < σ
  less : σ < ρ
  unit : ρ < 1
  large : 1 ≤ C
  letter : ∀ i, ∀ x ∈ U, ∀ y ∈ U,
    σ * dist y x ≤ dist (φ i y) (φ i x) ∧ dist (φ i y) (φ i x) ≤ ρ * dist y x
  size : ∀ w : List A, σ ^ w.length ≤ scale φ I w ∧ scale φ I w ≤ ρ ^ w.length
  pair : ∀ w : List A, ∀ x ∈ U, ∀ y ∈ U,
    dist (RealMultipliers.word φ w y) (RealMultipliers.word φ w x) ≤
      C * scale φ I w * dist y x ∧
    scale φ I w * dist y x ≤
      C * dist (RealMultipliers.word φ w y) (RealMultipliers.word φ w x)
  logarithmic : ∀ w : List A, ∀ x ∈ U,
    ‖deriv (deriv (RealMultipliers.word φ w)) x / deriv (RealMultipliers.word φ w) x‖ ≤ C

variable [Fintype A] [Nonempty A]

/-- Equation plane:eq:geom, on the open enlargement around I. -/
theorem geometry (p : Nest F I V) :
    ∃ σ ρ C : ℝ, Geometry φ I (interior V) σ ρ C := by
  obtain ⟨d⟩ := data p
  let σ := min d.C⁻¹ (d.ρ / 2)
  let C := max (d.maximum^2) d.loss
  have pos : 0 < σ :=
    lt_min (inv_pos.mpr (zero_lt_one.trans_le d.big)) (half_pos d.small.1)
  have ls : σ < d.ρ := (min_le_right _ _).trans_lt (half_lt_self d.small.1)
  have le : σ ≤ d.C⁻¹ := min_le_left _ _
  have high : d.maximum^2 ≤ C := le_max_left _ _
  refine ⟨σ,d.ρ,C,pos,ls,d.small.2,(one_le_pow₀ d.large).trans high,?_,?_,?_,?_⟩

  · intro i x hx y hy
    have h := letters d i (interior_subset hx) (interior_subset hy)
    exact ⟨(mul_le_mul_of_nonneg_right le dist_nonneg).trans h.1,h.2⟩
  · intro w
    have h := lengths d p w
    exact ⟨(pow_le_pow_left₀ pos.le le _).trans h.1,h.2⟩
  · intro w x hx y hy
    have h := compare d p w (interior_subset hx) (interior_subset hy)
    have nn : 0 ≤ scale φ I w := supNorm_nonneg _ _
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right high nn) dist_nonneg),
      h.2.trans (mul_le_mul_of_nonneg_right high dist_nonneg)⟩
  · intro w x hx
    exact (curvature d w hx).trans (le_max_right _ _)

/-- The compact sets are fixed before taking the large equal-length block. -/
theorem blocked (F : OpenFamily Ω φ) :
    ∃ I V, ∀ᶠ n : ℕ in atTop, ∀ h : 0 < n,
      Nest (blocked_family F h) I V ∧
        ∃ σ ρ C : ℝ, Geometry (TestGeometry.product φ : Word A n → ℂ → ℂ)
          I (interior V) σ ρ C := by
  obtain ⟨I,V,h⟩ := nested_blocks F
  exact ⟨I,V,h.mono fun _ p e => ⟨p e,geometry (p e)⟩⟩

end CutOverlaps.Reach
end

/-! Propagation from the image of the original compact set under any word
of length at most m. No affine or pressure hypothesis is used. -/

noncomputable section
open Set Metric Filter Topology
open scoped Classical
namespace CutOverlaps.Reach
open Zeros

variable {U V I J L : Set ℂ} {u z : ℂ} {f : ℂ → ℂ} {σ c r M ε : ℝ} {m n a : ℕ}

open History History.Sets Components Distortion RealMultipliers
open MobiusOverlaps.Cuts (Word extend)
variable {A : Type*} {φ : A → ℂ → ℂ} {Ω : Set ℂ} {F : OpenFamily Ω φ}
    {x y : ℂ} {ρ C : ℝ}

variable [Fintype A] [Nonempty A]

theorem image_disk (p : Nest F I V) (g : Geometry φ I (interior V) σ ρ C)
    (hr : 0 < r) (sub : closedBall x r ⊆ I) (w : List A) (len : w.length ≤ m) :
    ball (RealMultipliers.word φ w x) (r / C / 2 * σ^m) ⊆
      RealMultipliers.word φ w '' I := by
  have hx := sub (mem_closedBall_self hr.le)
  have hd := (F.hol w).differentiableOn.diffContOnCl_ball
    (sub.trans (p.sys.sub.trans p.inside))
  have right : ∃ᶠ z in 𝓝 x, RealMultipliers.word φ w z ≠ RealMultipliers.word φ w x := by
    obtain ⟨d⟩ := data p
    by_contra! bad
    have e : RealMultipliers.word φ w =ᶠ[𝓝 x] fun _ => RealMultipliers.word φ w x := bad
    exact norm_pos_iff.mp (positive d w (p.sys.sub hx)) (e.deriv_eq.trans (deriv_const _ _))
  rw [show r / C / 2 * σ^m = (σ^m*r/C)/2 by ring]
  refine (hd.ball_subset_image_closedBall hr ?_ right).trans (image_mono sub)
  intro z hz
  have inZ := sub (sphere_subset_closedBall hz)
  have le := (g.pair w x (p.sys.inside hx) z (p.sys.inside inZ)).2
  rw [mem_sphere.mp hz] at le
  rw [←dist_eq_norm,div_le_iff₀ (zero_lt_one.trans_le g.large),mul_comm (dist _ _)]
  exact (mul_le_mul_of_nonneg_right
    ((pow_le_pow_of_le_one g.pos.le (g.less.trans g.unit).le len).trans (g.size w).1)
    hr.le).trans le

/-- Equation plane:eq:propagate, including the empty word and the zero function. -/
theorem propagate (p : Nest F I V) (op : IsOpen U) (conn : IsConnected U)
    (inside : I ⊆ U) (target : IsCompact L) (inner : L ⊆ U) :
    ∃ d > (0:ℝ), ∀ m : ℕ, ∀ w : List A, w.length ≤ m →
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f U → (∀ z ∈ U, ‖f z‖ ≤ 1) →
        supNorm L f ≤ (supNorm (RealMultipliers.word φ w '' I) f) ^ (d / (m+1)) := by
  obtain ⟨σ,ρ,C,g⟩ := geometry p
  obtain ⟨i⟩ := (inferInstance : Nonempty A)
  obtain ⟨x,hx⟩ := F.conn.nonempty
  have h := p.trap i (subset_closure (mem_image_of_mem _ hx))
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp h)
  have pc := zero_lt_one.trans_le g.large
  obtain ⟨d,pd,all⟩ := from_disk op conn p.compact inside target inner
    (show 0 < r/C/2 by positivity) g.pos (g.less.trans g.unit).le
  refine ⟨d,pd,?_⟩
  intro m w hw
  have maps : MapsTo (RealMultipliers.word φ w) I I :=
    invariant_word (fun a => (p.sys.forward a).mono_left p.sys.sub) w
  exact all m _ (maps (interior_subset h)) _ (maps.image_subset.trans inside)
    (image_disk p g hr sub w hw)

end CutOverlaps.Reach
end
