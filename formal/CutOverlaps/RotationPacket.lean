import CutOverlaps.RotationSeparation
import CutOverlaps.RotationTransport

/-! The moving part of a difference is a genuine affine probe.
Taking it commutes with every inverse rotation of a word. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace PacketTest
open Probe Independent Orbit
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {n m j L h : ℕ} {x y z w i t : Path A} {a κ ε : ℝ}

def moving (s : A → RatioMark K) (c : A → Space K) (V F : Plane K)
    (n j : ℕ) (x y : Path A) :=
  test s c V n j x y - test s c F n j x y

theorem quiet (v : invariant s V) (f : invariant s F) (sub : V ≤ F) :
    silent V (moving s c V F n j x y) := by
  intro z hz
  rw [moving,Prod.snd_sub,ContinuousLinearMap.sub_apply,
    silent_test v _ hz,silent_test f _ (sub hz),sub_zero]

theorem projected (sub : V ≤ F) (s : A → RatioMark K) (c : A → Space K) (n j : ℕ)
    (x y : Path A) (u : Space K) :
    perpendicular F (Probe.apply (test s c V n j x y) u) =
      Probe.apply (test s c F n j x y) u := by
  simp only [test_value,Probe.drift,spin_apply,map_smul,map_sub,map_add,perpendicular_right sub]

theorem active_test (sub : V ≤ F) (s : A → RatioMark K) (c : A → Space K) (n j : ℕ)
    (x y : Path A) (u : Space K) :
    active F (Probe.apply (test s c V n j x y) u) =
      Probe.apply (moving s c V F n j x y) u := by
  rw [Orbit.active,projected sub,moving,Probe.apply,Probe.apply,Probe.apply,
    Prod.fst_sub,Prod.snd_sub,ContinuousLinearMap.sub_apply]
  abel

theorem inverse (v : invariant s V) (n : ℕ) (x : Path A) (u : Space K) :
    perpendicular V (Transport.angle s n x u) = Transport.angle s n x (perpendicular V u) := by
  unfold Transport.angle
  apply (multiply s n x).unitaryPart.injective
  rw [←rotate v,spin_apply,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]

theorem active_inverse (f : invariant s F) (n : ℕ) (x : Path A) (u : Space K) :
    active F (Transport.angle s n x u) = Transport.angle s n x (active F u) := by
  rw [Orbit.active,Orbit.active,inverse f,map_sub]


end PacketTest
end CutOverlaps.Dictionary.MetricCode
end

/-! Every scalar used to separate packets is a coefficient of
the affine moving probe. This is exact before taking norms. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace PacketTest
open Probe Independent Orbit
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {n m j L h : ℕ} {x y z w i t : Path A} {a κ ε : ℝ}

def coefficient (u : Form K) : Option K → Space K
  | none => u.1
  | some i => u.2 (EuclideanSpace.single i 1)

theorem entry (s : A → RatioMark K) (c : A → Space K) (V F : Plane K) (n j : ℕ)
    (x y : Path A) (i : K) (k : Option K) :
    (coefficient (moving s c V F n j x y) k) i = (4:ℝ)^j *
      (Levels.entry s c (Record.moving V F) n x i k -
        Levels.entry s c (Record.moving V F) n y i k) := by
  cases k with
  | none =>
    change (((4:ℝ)^j • (Probe.drift s c V n x - Probe.drift s c V n y) -
      (4:ℝ)^j • (Probe.drift s c F n x - Probe.drift s c F n y)) : Space K) i =
      4^j * ((Probe.drift s c V n x i - Probe.drift s c F n x i) -
        (Probe.drift s c V n y i - Probe.drift s c F n y i))
    simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  | some k =>
    let e := EuclideanSpace.single k (1:ℝ)
    rw [coefficient,moving,Prod.snd_sub,ContinuousLinearMap.sub_apply,linear_test,linear_test]
    change _ = 4^j * ((spin V (multiply s n x) e i - spin F (multiply s n x) e i) -
      (spin V (multiply s n y) e i - spin F (multiply s n y) e i))
    simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,e]
    ring

theorem coefficient_bound (u : Form K) (i : K) (k : Option K) :
    |coefficient u k i| ≤ ‖u‖ := by
  rw [←Real.norm_eq_abs]
  refine (PiLp.norm_apply_le _ _).trans ?_
  cases k with
  | none => exact le_max_left _ _
  | some k =>
    have le := u.2.le_opNorm (EuclideanSpace.single k (1:ℝ))
    rw [show ‖EuclideanSpace.single k (1:ℝ)‖ = 1 by simp,mul_one] at le
    exact le.trans (le_max_right _ _)

theorem bound (s : A → RatioMark K) (c : A → Space K) (V F : Plane K) (n j : ℕ)
    (x y : Path A) (i : K) (k : Option K) :
    Levels.separation s c (Record.moving V F) n j x y i k ≤ ‖moving s c V F n j x y‖ := by
  have h := coefficient_bound (moving s c V F n j x y) i k
  rw [entry,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 4^j)] at h
  exact h


end PacketTest
end CutOverlaps.Dictionary.MetricCode
end

/-! For a rival, undo its own rotation and that of the probe
word. The resulting test vector is independent of the later
rotation word. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace PacketTest
open Probe Independent Orbit
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {n m j L h : ℕ} {x y z w i t : Path A} {a κ ε : ℝ}

def vector (s : A → RatioMark K) (c : A → Space K) (V : Plane K)
    (n m j : ℕ) (x y w : Path A) :=
  Transport.angle s m w (Transport.angle s n y
    (Probe.apply (test s c V n j x y) (Natural.B s c m w)))

theorem vector_active (f : invariant s F) (sub : V ≤ F)
    (c : A → Space K) (n m j : ℕ) (x y w : Path A) :
    ‖Orbit.active F (vector s c V n m j x y w)‖ =
      ‖Probe.apply (moving s c V F n j x y) (Natural.B s c m w)‖ := by
  rw [vector,active_inverse f,active_inverse f,active_test sub,
    LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]

theorem vector_mem (v : invariant s V) (c : A → Space K) (n m j : ℕ) (x y w : Path A) :
    vector s c V n m j x y w ∈ Vᗮ := by
  apply Submodule.starProjection_eq_self_iff.mp
  change perpendicular V _ = _
  rw [vector,inverse v,inverse v,projected (le_refl V)]

include norm in
theorem vector_size (tiny : ‖test s c V n j x y‖ ≤ Probe.size K) (m : ℕ) (w : Path A) :
    ‖vector s c V n m j x y w‖ ≤ 2*Probe.size K := by
  let u := test s c V n j x y
  have bound : ‖u.2 (Natural.B s c m w)‖ ≤ ‖u.2‖ := (u.2.le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (Layout.unit s c norm _ _))
  have trans : ‖u.1‖ ≤ Probe.size K := (show ‖u.1‖ ≤ ‖u‖ from le_max_left _ _).trans tiny
  have lin : ‖u.2‖ ≤ Probe.size K := (show ‖u.2‖ ≤ ‖u‖ from le_max_right _ _).trans tiny
  rw [vector,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,Probe.apply,two_mul]
  exact (norm_add_le _ _).trans (add_le_add trans (bound.trans lin))


end PacketTest
end CutOverlaps.Dictionary.MetricCode
end

/-! A rival is separated on some pair of packet members. The
two center corrections cost at most one bit in the moving norm. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace PacketTest
open Probe Independent Orbit
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {n m j L h : ℕ} {x y z w i t : Path A} {a κ ε : ℝ}

theorem cancel (ev : Even L) : (4:ℝ)^(L/2) * period L = 1 := by
  have eq : 2*(L/2) = L := Nat.mul_div_cancel' (even_iff_two_dvd.mp ev)
  rw [show (4:ℝ) = 2^2 by norm_num,←pow_mul,eq,TestGeometry.cancel_period]

theorem reduce (ev : Even L) {d : ℝ} (le : (4:ℝ)^(j+L/2)*d ≤ 1) :
    (4:ℝ)^j*d ≤ period L := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 4^(L/2))
  rw [cancel ev,←mul_assoc,←pow_add,add_comm (L/2)]
  exact le

theorem twice (t : ℝ) : 2*tolerance (t+1) = tolerance t := by
  simpa only [pow_one,Nat.cast_one,add_sub_cancel_right] using tolerance_cost 1 (t+1)

theorem separate (ev : Even L) (room : 4*a+2 ≤ L)
    {x y z w : ℝ} (near : (4:ℝ)^(j+L/2) * |x-z| ≤ 1)
    (close : (4:ℝ)^(j+L/2) * |y-w| ≤ 1)
    (far : tolerance ((a+a)+(a+a)) < (4:ℝ)^j * |z-w|) :
    tolerance (4*a+1) ≤ (4:ℝ)^j * |x-y| := by
  have tri := dist_triangle4 z x y w
  rw [Real.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq,abs_sub_comm z x] at tri
  have le : period L ≤ tolerance (4*a+1+1) := tolerance_anti (by linarith only [room])
  rw [show a+a+(a+a) = 4*a by ring] at far
  linarith only [reduce ev near,reduce ev close,far,le,twice (4*a),twice (4*a+1),
    mul_le_mul_of_nonneg_left tri (by positivity : (0:ℝ) ≤ 4^j)]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

theorem apart (ev : Even L) (room : 4*a+2 ≤ L)
    (hy : Independent.rival s c V F n j L a x y) :
    tolerance (4*a+1) ≤ ‖moving s c V F n j x y‖ := by
  obtain ⟨_,_,z,hz,w,hw,i,k,far⟩ := hy
  exact (separate ev room (hz.2.1 (i,k)) (hw.2.1 (i,k)) far).trans (bound _ _ _ _ _ _ _ _ i k)


end PacketTest
end CutOverlaps.Dictionary.MetricCode
end

/-! Except on the small exceptional set of its moving probe, the
test vector is long enough to sample the orbit. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace PacketTest
open Probe Independent Orbit
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {n m j L h : ℕ} {x y z w i t : Path A} {a κ ε : ℝ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

theorem amplitude (f : invariant s F) (sub : V ≤ F)
    (ev : Even L) (room : 4*a+2 ≤ L) (big : 4*a+1 ≤ ε/4*h)
    (hy : Independent.rival s c V F n j L a x y)
    (live : w ∉ Strike.miss s c m (tolerance (ε/4*h)) (moving s c V F n j x y)) :
    tolerance (ε/2*h) ≤ ‖Orbit.active F (vector s c V n m j x y w)‖ := by
  rw [vector_active f sub]
  have small := (tolerance_anti big).trans (apart ev room hy)
  have eq : tolerance (ε/2*h) = tolerance (ε/4*h)*tolerance (ε/4*h) := by
    rw [←Grid.tolerance_add,show ε/4*h+ε/4*h = ε/2*h by ring]
  rw [eq]
  exact (mul_le_mul_of_nonneg_left small (tolerance_pos _).le).trans (not_lt.mp live)

theorem center_bound (f : invariant s F) (hy : Independent.rival s c V F n j L a x y) :
    ‖test s c V n j x y‖ ≤ Probe.size K :=
  Probe.upper f hy.1 hy.2.1

include norm in
theorem vectors (f : invariant s F) (v : invariant s V)
    (hy : Independent.rival s c V F n j L a x y) (w : Path A) (m : ℕ) :
    vector s c V n m j x y w ∈ Vᗮ ∧ ‖vector s c V n m j x y w‖ ≤ 2*Probe.size K :=
  ⟨vector_mem v c n m j x y w,vector_size norm (center_bound f hy) m w⟩


end PacketTest
end CutOverlaps.Dictionary.MetricCode
end

/-! The relative mesh depends on the intervening rotation word
only through its scalar. Uniform bounds use the two clock endpoints. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace PacketTest
open Probe Independent Orbit
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {n m j L h : ℕ} {x y z w i t : Path A} {a κ ε : ℝ}

def scale (s : A → RatioMark K) (m j : ℕ) (w : Path A) (d : ℝ) :=
  ((4:ℝ)^j * (multiply s m w).ratio * d)⁻¹

def width (K : Type*) [Fintype K] := ⌈6*Probe.size K⌉₊+1

theorem wide (K : Type*) [Fintype K] : 6*Probe.size K < width K := by
  rw [width,Nat.cast_add,Nat.cast_one]
  exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_of_pos_right _ zero_lt_one)

theorem width_pos (K : Type*) [Fintype K] : 0 < width K := Nat.succ_pos _

theorem scale_pos (s : A → RatioMark K) (m j : ℕ) (w i : Path A) :
    0 < scale s m j w (multiply s m i).ratio :=
  inv_pos.mpr (mul_pos (mul_pos (by positivity) (multiply s m w).pos) (multiply s m i).pos)

include r in
theorem unit (high : r.hi*m ≤ j) (w i : Path A) :
    scale s m j w (multiply s m i).ratio ∈ Ioc (0:ℝ) 1 := by
  refine ⟨scale_pos _ _ _ _ _,inv_le_one_of_one_le₀ ?_⟩
  rw [mul_assoc,ratio_time,ratio_time,←Grid.tolerance_add,Probe.power]
  have hw : Reverse.front s w m ≤ j := (Natural.duration r m w).2.trans high
  have hi : Reverse.front s i m ≤ j := (Natural.duration r m i).2.trans high
  have le := tolerance_anti (show Reverse.front s w m + Reverse.front s i m - 2*j ≤ 0 by
    linarith only [hw,hi])
  simpa only [tolerance,neg_zero,Real.rpow_zero] using le

include r in
theorem fast (enough : L ≤ r.lo*m) (w : Path A) : (multiply s m w).ratio ≤ period L := by
  rw [ratio_time]
  exact tolerance_anti (enough.trans (Natural.duration r m w).1)


end PacketTest
end CutOverlaps.Dictionary.MetricCode
end

/-! Normalize the observation by the target ratio. After this
normalization each word acts by its drift and its orthogonal part. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace PacketTest
open Probe Independent Orbit
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {n m j L h : ℕ} {x y z w i t : Path A} {a κ ε : ℝ}

def frame (s : A → RatioMark K) (c : A → Space K) (V : Plane K) (n : ℕ)
    (x : Path A) (u : Space K) := Probe.drift s c V n x + spin V (multiply s n x) u

def actual (V : Plane K) (n : ℕ) (x z : Path A) :=
  Natural.B s (offsets c V) n x + (multiply s n x).act (Natural.code r (normalized norm V) z)

def scene (m : ℕ) (w i t : Path A) := Natural.code r norm (joinAt m (w,joinAt m (i,t)))

def basepoint (s : A → RatioMark K) (c : A → Space K) (m : ℕ) (w i : Path A) :=
  Natural.B s c m w + (multiply s m w).act (Natural.B s c m i)

theorem true_frame (v : invariant s V) (n : ℕ) (x z : Path A) :
    (multiply s n x).ratio⁻¹ • actual r norm V n x z =
      frame s c V n x (Natural.code r norm z) := by
  have eq : perpendicular V (Natural.B s c n x) = Natural.B s (offsets c V) n x := by
    rw [Natural.B,Affine.point,affine_prefix v,map_zero]
    rfl
  rw [actual,frame,Probe.drift,Record.displacement,map_smul,eq,rotate v,projected_code r norm v,
    RatioMark.act_unitary,smul_add,inv_smul_smul₀ (multiply s n x).pos.ne']

theorem compose (m : ℕ) (x z : Path A) :
    Natural.code r norm (joinAt m (x,z)) =
      Natural.B s c m x + (multiply s m x).act (Natural.code r norm z) :=
  inserted_code r norm (m,x) z

theorem scene_eq (m : ℕ) (w i t : Path A) :
    scene r norm m w i t = basepoint s c m w i +
      (multiply s m w).act ((multiply s m i).act (Natural.code r norm t)) := by
  rw [scene,compose,compose,map_add,←add_assoc]
  rfl

theorem scene_close (m : ℕ) (w i t : Path A) :
    dist (scene r norm m w i t) (Natural.B s c m w) ≤ (multiply s m w).ratio := by
  rw [scene,compose,dist_self_add_left,Layout.scaled_difference]
  exact mul_le_of_le_one_right (multiply s m w).pos.le (code_bound r norm _)


end PacketTest
end CutOverlaps.Dictionary.MetricCode
end

/-! Invert the nominal center using only the known intervening
words and the observed point. For a different center with the
same ratio the residual is an affine difference. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace PacketTest
open Probe Independent Orbit
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {n m j L h : ℕ} {x y z w i t : Path A} {a κ ε : ℝ}

def reverseTurn (s : A → RatioMark K) (n m : ℕ) (y w i : Path A) : Turn K :=
  ((Transport.angle s n y).trans (Transport.angle s m w)).trans (Transport.angle s m i)

def recover (s : A → RatioMark K) (n m j : ℕ) (y w i : Path A) (u : Space K) :=
  scale s m j w (multiply s m i).ratio • reverseTurn s n m y w i u

def decode (s : A → RatioMark K) (c : A → Space K) (V : Plane K) (n m j : ℕ)
    (y w i : Path A) (o : Space K) :=
  recover s n m j y w i ((4:ℝ)^j • ((multiply s n y).ratio⁻¹ • o -
    frame s c V n y (basepoint s c m w i)))

theorem continuous_decode (s : A → RatioMark K) (c : A → Space K) (V : Plane K)
    (n m j : ℕ) (y w i : Path A) : Continuous (decode s c V n m j y w i) := by
  unfold decode recover
  exact continuous_const.smul ((reverseTurn _ _ _ _ _ _).continuous.comp
    (continuous_const.smul ((continuous_const.smul continuous_id).sub continuous_const)))

theorem recover_add (s : A → RatioMark K) (n m j : ℕ) (y w i : Path A) (u v : Space K) :
    recover s n m j y w i (u+v) = recover s n m j y w i u + recover s n m j y w i v := by
  rw [recover,recover,recover,map_add,smul_add]

theorem recover_dist (s : A → RatioMark K) (n m j : ℕ) (y w i : Path A) (u v : Space K) :
    dist (recover s n m j y w i u) (recover s n m j y w i v) =
      scale s m j w (multiply s m i).ratio * dist u v :=
  placed_dist (reverseTurn _ _ _ _ _ _) (scale_pos _ _ _ _ _).le u v

theorem recovered (s : A → RatioMark K) (n m j : ℕ) (y w i : Path A) (u : Space K) :
    recover s n m j y w i ((4:ℝ)^j • (multiply s n y).unitaryPart
      ((multiply s m w).act ((multiply s m i).act u))) = u := by
  rw [recover,map_smul]
  change scale s m j w (multiply s m i).ratio • ((4:ℝ)^j •
    (multiply s m i).unitaryPart.symm ((multiply s m w).unitaryPart.symm
      ((multiply s n y).unitaryPart.symm ((multiply s n y).unitaryPart _)))) = u
  rw [LinearIsometryEquiv.symm_apply_apply,RatioMark.act_unitary,map_smul,
    LinearIsometryEquiv.symm_apply_apply,RatioMark.act_unitary,map_smul,map_smul,
    LinearIsometryEquiv.symm_apply_apply,←mul_smul ((4:ℝ)^j),←mul_smul _ (multiply s m i).ratio,
    scale,inv_smul_smul₀ (mul_pos (mul_pos (by positivity : 0 < (4:ℝ)^j)
      (multiply s m w).pos) (multiply s m i).pos).ne']


end PacketTest
end CutOverlaps.Dictionary.MetricCode
end

/-! Changing the center and truncating the probe word both cost
only a constant times the fine relative resolution. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace PacketTest
open Probe Independent Orbit
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {n m j L h : ℕ} {x y z w i t : Path A} {a κ ε : ℝ}

theorem size_eval (u : Form K) (v : Space K) (hv : ‖v‖ ≤ 1) :
    ‖Probe.apply u v‖ ≤ 2*‖u‖ := by
  have low : ‖u.2 v‖ ≤ ‖u.2‖ :=
    (u.2.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  rw [Probe.apply,two_mul]
  exact (norm_add_le _ _).trans (add_le_add (le_max_left _ _) (low.trans (le_max_right _ _)))

theorem different (s : A → RatioMark K) (c : A → Space K) (V : Plane K)
    (n j : ℕ) (x y z : Path A) (u : Space K) :
    dist (Probe.apply (test s c V n j z y) u) (Probe.apply (test s c V n j x y) u) =
      ‖Probe.apply (test s c V n j x z) u‖ := by
  rw [dist_comm,dist_eq_norm,test_value,test_value,test_value,←smul_sub,sub_sub_sub_cancel_right]

theorem tighten (ev : Even L) (close : ‖test s c V n (j+L/2) x z‖ ≤ Probe.size K) :
    ‖test s c V n j x z‖ ≤ Probe.size K * period L := by
  have eq : test s c V n (j+L/2) x z = (4:ℝ)^(L/2) • test s c V n j x z := by
    rw [Probe.test,Probe.test,add_comm j,pow_add,mul_smul,mul_smul]
    rfl
  rw [eq,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (4:ℝ)^(L/2))] at close
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 4^(L/2))
  rw [mul_left_comm _ (Probe.size K),cancel ev,mul_one]
  exact close

theorem error (ev : Even L) (enough : L ≤ r.lo*m)
    (close : ‖test s c V n (j+L/2) x z‖ ≤ Probe.size K)
    (near : ‖test s c V n j x y‖ ≤ Probe.size K) (w i t : Path A) :
    dist (Probe.apply (test s c V n j z y) (scene r norm m w i t))
      (Probe.apply (test s c V n j x y) (Natural.B s c m w)) ≤
        3*Probe.size K * period L := by
  let P := scene r norm m w i t
  refine (dist_triangle _ (Probe.apply (test s c V n j x y) P) _).trans ?_
  rw [different]
  have h₁ := (size_eval (test s c V n j x z) P (code_bound r norm _)).trans
    (mul_le_mul_of_nonneg_left (tighten ev close) (by norm_num : (0:ℝ) ≤ 2))
  have h₂ := (Strike.variation (test s c V n j x y) P (Natural.B s c m w)).trans
    (mul_le_mul near ((scene_close r norm m w i t).trans (fast r enough w))
      dist_nonneg (size_pos K).le)
  exact (add_le_add h₁ h₂).trans_eq (by ring)


end PacketTest
end CutOverlaps.Dictionary.MetricCode
end

/-! Exact identity for the centered reading. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace PacketTest
open Probe Independent Orbit
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {n m j L h : ℕ} {x y z w i t : Path A} {a κ ε : ℝ}

theorem commute (v : invariant s V) (m : ℕ) (w : Path A) (u : Space K) :
    perpendicular V ((multiply s m w).act u) = (multiply s m w).act (perpendicular V u) := by
  rw [RatioMark.act_unitary,RatioMark.act_unitary,map_smul,←spin_apply,rotate v]

theorem perfect (v : invariant s V) (n m j : ℕ) (y w i t : Path A) :
    recover s n m j y w i ((4:ℝ)^j • (frame s c V n y (scene r norm m w i t) -
      frame s c V n y (basepoint s c m w i))) = Natural.code r (normalized norm V) t := by
  rw [frame,frame,scene_eq,add_sub_add_left_eq_sub,map_add,add_sub_cancel_left,
    rotate v,commute v,commute v,projected_code r norm v,recovered]

theorem reading (v : invariant s V)
    (same : (multiply s n y).ratio = (multiply s n z).ratio)
    (m j : ℕ) (w i t : Path A) :
    decode s c V n m j y w i (actual r norm V n z (joinAt m (w,joinAt m (i,t)))) =
      Natural.code r (normalized norm V) t + recover s n m j y w i
        (Probe.apply (test s c V n j z y) (scene r norm m w i t)) := by
  rw [decode,same,true_frame r norm v,←perfect r norm v n m j y w i t,
    ←recover_add,test_value,←smul_add]
  change recover s n m j y w i ((4:ℝ)^j • (frame s c V n z (scene r norm m w i t) -
      frame s c V n y (basepoint s c m w i))) =
    recover s n m j y w i ((4:ℝ)^j • ((frame s c V n y (scene r norm m w i t) -
      frame s c V n y (basepoint s c m w i)) + (frame s c V n z (scene r norm m w i t) -
      frame s c V n y (scene r norm m w i t))))
  rw [add_comm (_-_) (_-_),sub_add_sub_cancel]


end PacketTest
end CutOverlaps.Dictionary.MetricCode
end

/-! Actual decoding is within a fixed number of meshes of the
ideal translated point. The decoder uses no hidden samples. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace PacketTest
open Probe Independent Orbit
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {n m j L h : ℕ} {x y z w i t : Path A} {a κ ε : ℝ}

def shift (s : A → RatioMark K) (c : A → Space K) (V : Plane K)
    (n m j : ℕ) (x y w i : Path A) :=
  placed (Transport.angle s m i) (scale s m j w (multiply s m i).ratio)
    (vector s c V n m j x y w)

def level (s : A → RatioMark K) (m j : ℕ) (w i : Path A) :=
  Transport.level (scale s m j w (multiply s m i).ratio)

theorem fit (v : invariant s V) (ev : Even L) (enough : L ≤ r.lo*m)
    (high : r.hi*m ≤ j) (fine : h+h ≤ L)
    (same : (multiply s n y).ratio = (multiply s n z).ratio)
    (close : ‖test s c V n (j+L/2) x z‖ ≤ Probe.size K)
    (near : ‖test s c V n j x y‖ ≤ Probe.size K) (w i t : Path A) :
    dist (decode s c V n m j y w i (actual r norm V n z (joinAt m (w,joinAt m (i,t)))))
      (Natural.code r (normalized norm V) t + shift s c V n m j x y w i) <
      width K * period (level s m j w i + (h+h)) := by
  let l := scale s m j w (multiply s m i).ratio
  let k := level s m j w i
  have ok := unit r high w i
  have hi : l ≤ 2*period k := (Transport.levels ok.1 ok.2).2
  have le : period L ≤ period (h+h) := tolerance_anti (Nat.cast_le.mpr fine)
  have eq : shift s c V n m j x y w i =
      recover s n m j y w i (Probe.apply (test s c V n j x y) (Natural.B s c m w)) := rfl
  rw [eq,reading r norm v same,dist_add_left,recover_dist,Orbit.mesh]
  have sz := size_pos K
  have pay := (error r norm ev enough close near w i t).trans
    (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 3*Probe.size K))
  refine (mul_le_mul hi pay dist_nonneg (by have := period_pos k; positivity)).trans_lt ?_
  have less := mul_lt_mul_of_pos_right (wide K) (mul_pos (period_pos k) (period_pos (h+h)))
  change 2*period k*(3*Probe.size K*period (h+h)) < width K * (period k*period (h+h))
  linarith only [less]


end PacketTest
end CutOverlaps.Dictionary.MetricCode
end

/-! Relate the packet predicates to validated decoding estimates,
including self-decoding and the reverse comparison. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace PacketTest
open Probe Independent Orbit
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {n m j L h : ℕ} {x y z w i t : Path A} {a κ ε : ℝ}

structure Setup (V F : Plane K) (m j L h : ℕ) : Prop where
  v : invariant s V
  f : invariant s F
  sub : V ≤ F
  even : Even L
  fast : L ≤ r.lo*m
  high : r.hi*m ≤ j
  fine : h+h ≤ L

theorem self (s : A → RatioMark K) (c : A → Space K) (V : Plane K)
    (n m j : ℕ) (x w i : Path A) : shift s c V n m j x x w i = 0 := by
  simp only [shift,placed,vector,test_value,sub_self,smul_zero,map_zero]

theorem reverse (s : A → RatioMark K) (c : A → Space K) (V : Plane K)
    (n j : ℕ) (x y : Path A) :
    ‖test s c V n j y x‖ = ‖test s c V n j x y‖ := by
  have eq : test s c V n j y x = -test s c V n j x y := by
    rw [Probe.test,Probe.test,←neg_sub,←neg_sub (spin V _),smul_neg,smul_neg]
    rfl
  rw [eq,norm_neg]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)
variable (q : Setup r V F m j L h)

include q in
theorem center (z' : Path A)
    (ok : z' ∈ Independent.packet s c V F n j L x)
    (same : (multiply s n y).ratio = (multiply s n x).ratio)
    (near : ‖test s c V n j x y‖ ≤ Probe.size K) (w i t : Path A) :
    dist (decode s c V n m j y w i (actual r norm V n z' (joinAt m (w,joinAt m (i,t)))))
      (Natural.code r (normalized norm V) t + shift s c V n m j x y w i) <
      width K * period (level s m j w i + (h+h)) :=
  fit r norm q.v q.even q.fast q.high q.fine (same.trans (common_ratio ok.1).symm)
    (Probe.upper q.f ok.1 ok.2) near w i t

include q in
theorem own (ok : z ∈ Independent.packet s c V F n j L x) (w i t : Path A) :
    dist (decode s c V n m j x w i (actual r norm V n z (joinAt m (w,joinAt m (i,t)))))
      (Natural.code r (normalized norm V) t) <
      width K * period (level s m j w i + (h+h)) := by
  have zero : ‖test s c V n j x x‖ ≤ Probe.size K := by
    simp only [Probe.test,sub_self,smul_zero]
    exact (show ‖(0 : Form K)‖ ≤ Probe.size K by rw [norm_zero]; exact (size_pos K).le)
  have cmp := center r norm q z ok rfl zero w i t
  rwa [self,add_zero] at cmp


end PacketTest
end CutOverlaps.Dictionary.MetricCode
end

/-! Accept if the nominal center lands near the low list and
no listed rival lands near the high list. Each test is Borel
in the observed point. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace PacketTest
open Probe Independent Orbit
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {n m j L h : ℕ} {x y z w i t : Path A} {a κ ε : ℝ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)
variable {T : Finset (Axis K)} {D β : ℝ} {S : Finset (Path A)}
    (q : Setup r V F m j L h)

def request (T : Finset (Axis K)) (V : Plane K) (n m j h : ℕ) (d : ℝ) (x w i : Path A) :=
  decode s c V n m j x w i ⁻¹'
    Book.hits r (normalized norm V) p T (level s m j w i) (h+h) d (width K)

def accept (T : Finset (Axis K)) (V : Plane K) (n m j h : ℕ) (D ε : ℝ)
    (x : Path A) (S : Finset (Path A)) (w i : Path A) :=
  request r norm p T V n m j h (Arc.lower D ε h) x w i \
    ⋃ y ∈ S, request r norm p T V n m j h (Arc.threshold D ε h) y w i

theorem measurable_request (T : Finset (Axis K)) (V : Plane K) (n m j h : ℕ) (d : ℝ)
    (x w i : Path A) : MeasurableSet (request r norm p T V n m j h d x w i) :=
  (continuous_decode _ _ _ _ _ _ _ _ _).measurable
    (Book.open_hits _ _ _ _ _ _ _ _).measurableSet

theorem measurable_accept (T : Finset (Axis K)) (V : Plane K) (n m j h : ℕ) (D ε : ℝ)
    (x : Path A) (S : Finset (Path A)) (w i : Path A) :
    MeasurableSet (accept r norm p T V n m j h D ε x S w i) :=
  (measurable_request _ _ _ _ _ _ _ _ _ _ _ _ _).diff
    (S.measurableSet_biUnion fun _ _ => measurable_request _ _ _ _ _ _ _ _ _ _ _ _ _)

include q in
theorem own_request (ok : z ∈ Independent.packet s c V F n j L x)
    (heavy : t ∈ Book.table r (normalized norm V) p T (level s m j w i) (h+h) β) :
    actual r norm V n z (joinAt m (w,joinAt m (i,t))) ∈ request r norm p T V n m j h β x w i :=
  ⟨t,heavy,own r norm q ok w i t⟩

include q in
theorem hit (ok : z ∈ Independent.packet s c V F n j L x)
    (same : (multiply s n y).ratio = (multiply s n x).ratio)
    (near : ‖test s c V n j x y‖ ≤ Probe.size K)
    (seen : actual r norm V n z (joinAt m (w,joinAt m (i,t))) ∈
      request r norm p T V n m j h β y w i) :
    t ∈ Book.shifted r (normalized norm V) p T (level s m j w i) (h+h) β
      (width K+width K) (shift s c V n m j x y w i) := by
  obtain ⟨t',heavy,close⟩ := seen
  have le := center r norm q z ok same near w i t
  refine ⟨t',heavy,(dist_triangle_left _ _
    (decode s c V n m j y w i (actual r norm V n z (joinAt m (w,joinAt m (i,t)))))).trans_lt ?_⟩
  rw [Nat.cast_add,add_mul]
  exact add_lt_add le close


end PacketTest
end CutOverlaps.Dictionary.MetricCode
end

/-! The two intervening words can be recovered from their
concatenated length-2m label. The test uses no future path. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace PacketTest
open Probe Independent Orbit
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {n m j L h : ℕ} {x y z w i t : Path A} {a κ ε : ℝ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)
variable {T : Finset (Axis K)} {D β : ℝ} {S : Finset (Path A)}
    (q : Setup r V F m j L h)

theorem same_request (t : ℝ) (hw : block 0 m w = block 0 m z)
    (hi : block 0 m i = block 0 m y) :
    request r norm p T V n m j h t x w i = request r norm p T V n m j h t x z y := by
  ext o
  simp only [request,mem_preimage,decode,level,recover,basepoint,scale,reverseTurn,Transport.angle,
    multiply_depends s _ hw,multiply_depends s _ hi,
    Natural.same_translation hw,Natural.same_translation hi]

theorem same_accept (hw : block 0 m w = block 0 m z)
    (hi : block 0 m i = block 0 m y) :
    accept r norm p T V n m j h D ε x S w i = accept r norm p T V n m j h D ε x S z y := by
  simp only [accept,same_request r norm p _ hw hi]

def selector (T : Finset (Axis K)) (V : Plane K) (n m j h : ℕ) (D ε : ℝ)
    (x : Path A) (S : Finset (Path A)) (u : Word A (2*m)) :=
  accept r norm p T V n m j h D ε x S (MobiusOverlaps.Cuts.extend u)
    (MobiusOverlaps.Cuts.shift m (MobiusOverlaps.Cuts.extend u))

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem halves (eq : block 0 (2*m) y = block 0 (2*m) (joinAt m (w,joinAt m (i,t)))) :
    block 0 m y = block 0 m w ∧ block 0 m (MobiusOverlaps.Cuts.shift m y) = block 0 m i := by
  constructor
  · rw [←front_block m w (joinAt m (i,t))]
    exact funext fun k => congrFun eq ⟨k.val,by omega⟩
  rw [←front_block m i t]
  funext k
  have same := congrFun eq ⟨k.val+m,by omega⟩
  have h := fresh_tail m w (joinAt m (i,t)) k.val (by omega)
  simp only [MobiusOverlaps.Cuts.block,MobiusOverlaps.Cuts.shift,Nat.cast_zero,Nat.cast_add,zero_add] at same h ⊢
  exact same.trans h

theorem accepted (w i t : Path A) :
    joinAt m (w,joinAt m (i,t)) ∈ response r (normalized norm V) n
      (selector r norm p T V n m j h D ε x S) z ↔
    actual r norm V n z (joinAt m (w,joinAt m (i,t))) ∈
      accept r norm p T V n m j h D ε x S w i := by
  obtain ⟨left,right⟩ := halves (read_extend (block 0 (2*m) (joinAt m (w,joinAt m (i,t)))))
  rw [response,mem_setOf_eq,selector,same_accept r norm p left right]
  rfl


end PacketTest
end CutOverlaps.Dictionary.MetricCode
end

/-! A true packet fails only by absence of a typical explanation
or by a high-list explanation of a rival. For a false packet one
fixed translation and the low list suffice. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace PacketTest
open Probe Independent Orbit
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable {n m j L h : ℕ} {x y z w i t : Path A} {a κ ε : ℝ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)
variable {T : Finset (Axis K)} {D β : ℝ} {S : Finset (Path A)}
    (q : Setup r V F m j L h)

def output (T : Finset (Axis K)) (V : Plane K) (n m j h : ℕ) (D ε : ℝ)
    (x : Path A) (S : Finset (Path A)) (z w i : Path A) :=
  {t | actual r norm V n z (joinAt m (w,joinAt m (i,t))) ∈
    accept r norm p T V n m j h D ε x S w i}

def moveHit (T : Finset (Axis K)) (V : Plane K) (n m j h : ℕ) (β : ℝ)
    (x y w i : Path A) :=
  Book.shifted r (normalized norm V) p T (level s m j w i) (h+h) β
    (width K+width K) (shift s c V n m j x y w i)

include q

theorem true_case (ok : z ∈ Independent.packet s c V F n j L x)
    (rivals : ∀ y ∈ S, Independent.rival s c V F n j L a x y) (w i : Path A) :
    (output r norm p T V n m j h D ε x S z w i)ᶜ ⊆
      (Book.table r (normalized norm V) p T (level s m j w i) (h+h) (Arc.lower D ε h))ᶜ ∪
        ⋃ y ∈ S, moveHit r norm p T V n m j h (Arc.threshold D ε h) x y w i := by
  intro t miss
  by_cases heavy : t ∈ Book.table r (normalized norm V) p T
      (level s m j w i) (h+h) (Arc.lower D ε h)
  · right
    have own := own_request r norm p q ok heavy
    have veto := not_not.mp (fun h => miss ⟨own,h⟩)
    obtain ⟨y,hy,seen⟩ := mem_iUnion₂.mp veto
    have rival := rivals y hy
    exact mem_iUnion₂.mpr ⟨y,hy,hit r norm p q ok (common_ratio rival.1)
      (center_bound q.f rival) seen⟩
  exact Or.inl heavy

theorem false_case (ok : z ∈ Independent.packet s c V F n j L y) (hy : y ∈ S)
    (rival : Independent.rival s c V F n j L a x y) (w i : Path A) :
    output r norm p T V n m j h D ε x S z w i ⊆
      (Book.table r (normalized norm V) p T (level s m j w i) (h+h) (Arc.threshold D ε h))ᶜ ∩
        moveHit r norm p T V n m j h (Arc.lower D ε h) y x w i := by
  intro t yes
  refine ⟨fun heavy => yes.2 (mem_iUnion₂.mpr ⟨y,hy,own_request r norm p q ok heavy⟩),?_⟩
  exact hit r norm p q ok (common_ratio rival.1).symm
    ((reverse s c V n j x y).le.trans (center_bound q.f rival)) yes.1


end PacketTest
end CutOverlaps.Dictionary.MetricCode
end
