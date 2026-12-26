import CutOverlaps.ConformalLocalization
import CutOverlaps.HeavyFibre
import CutOverlaps.HeavyNeighbors
import Mathlib.Analysis.Normed.Module.Normalize

/-! Log length and unit direction as one observation. Relative Euclidean errors give absolute errors in these coordinates. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}

def read (x : E) := (Real.log ‖x‖,normalize x)

theorem direction (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    ‖x‖ * dist (normalize x) (normalize y) ≤ 2 * dist x y := by
  rw [dist_eq_norm,←Real.norm_of_nonneg hx.le,←norm_smul,smul_sub,norm_smul_normalize,
    ←dist_eq_norm]
  apply (dist_triangle _ y _).trans
  have cost : dist y (‖x‖ • normalize y) ≤ dist x y := by
    calc
      _ = ‖(‖y‖ - ‖x‖) • normalize y‖ := by
        rw [sub_smul,norm_smul_normalize,dist_eq_norm]
      _ ≤ _ := by
        rw [norm_smul,norm_normalize (norm_pos_iff.mp hy),mul_one,Real.norm_eq_abs,
          abs_sub_comm,dist_eq_norm]
        exact abs_norm_sub_norm_le _ _
  linarith only [cost]

omit [InnerProductSpace ℝ E] in
theorem logarithm {t : ℝ} (hx : 0 < ‖x‖) (hy : 0 < ‖y‖)
    (small : dist x y ≤ t * ‖y‖) : Real.log ‖x‖ - Real.log ‖y‖ ≤ t := by
  rw [←Real.log_div hx.ne' hy.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ hy]
  rw [dist_eq_norm] at small
  linarith only [norm_sub_norm_le x y,small]

theorem near {t : ℝ} (hx : 0 < ‖x‖) (lo : 0 ≤ t) (hi : t ≤ 1/2)
    (close : dist x y ≤ t * ‖x‖) : dist (read x) (read y) ≤ 2*t := by
  have p := norm_sub_norm_le x y
  rw [←dist_eq_norm] at p
  have le : ‖x‖ ≤ 2*‖y‖ := by linarith only [p,close,mul_le_mul_of_nonneg_right hi hx.le]
  have hy : 0 < ‖y‖ := by linarith only [hx,le]
  rw [read,read,Prod.dist_eq,Real.dist_eq]
  refine max_le (abs_le.mpr ⟨?_,logarithm hx hy ?_⟩) ?_
  · have k := logarithm hy hx (by rw [dist_comm]; exact close)
    linarith only [lo,k]
  · linarith only [close,mul_le_mul_of_nonneg_left le lo]
  · exact le_of_mul_le_mul_left ((direction hx hy).trans (by linarith only [close])) hx

end Bearing
end CutOverlaps.Lorentz
end

/-! Inverse action on the log-length and direction of a displacement. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}

def back (h : Motion E) (p : ℝ × E) := (p.1-h.1.toAdd,h.2.symm p.2)

theorem reverse (h g : Motion E) (p : ℝ × E) : back (h*g) p = back g (back h p) := by
  apply Prod.ext
  · exact (sub_add_eq_sub_sub ..)
  rfl

theorem invariant (h : Motion E) (p q : ℝ × E) :
    dist (back h p) (back h q) = dist p q := by
  simp only [back,Prod.dist_eq,dist_sub_right,h.2.symm.isometry.dist_eq]

theorem unit (h : Motion E) (hx : 0 < ‖x‖) :
    ‖(back h (read x)).2‖ = 1 := by
  simp only [back,read,LinearIsometryEquiv.norm_map,norm_normalize (norm_pos_iff.mp hx)]

theorem detect (h g : Motion E) (p : ℝ × E) {r : ℝ}
    (le : dist (back h p) (back g p) ≤ r) :
    |h.1.toAdd - g.1.toAdd| ≤ r ∧ dist (h.2.symm p.2) (g.2.symm p.2) ≤ r := by
  rw [back,back,Prod.dist_eq,Real.dist_eq] at le
  simpa only [max_le_iff,sub_sub_sub_cancel_left,abs_sub_comm g.1.toAdd h.1.toAdd] using le

variable [FiniteDimensional ℝ E] {I U K : Set E} (c : Collar I U)
  {F G : Lift E} (f : F.forward U)

include c f in
theorem change_base (hx : x ∈ I) (hy : y ∈ I) {p : ℝ × E} (one : ‖p.2‖ = 1) :
    dist (back (F.motion x) p) (back (F.motion y) p) ≤ c.speed * dist x y := by
  rw [back,back,Prod.dist_eq,dist_comm x,dist_eq_norm y,Real.dist_eq,sub_sub_sub_cancel_left]
  apply max_le (c.height_lipschitz F f hx hy)
  change dist ((F.orth x).symm p.2) ((F.orth y).symm p.2) ≤ _
  rw [←(F.orth y).isometry.dist_eq,LinearIsometryEquiv.apply_symm_apply,dist_eq_norm]
  have le := c.orth_lipschitz F f hx hy ((F.orth x).symm p.2)
  rwa [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.norm_map,one,mul_one] at le

end Bearing
end CutOverlaps.Lorentz
end

/-! The exact chord identity gives a relative first-order estimate on the full compact set, without taking a segment in the domain. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}

theorem read_scaled (U : E ≃ₗᵢ[ℝ] E) {z w : E} {d : ℝ} (pd : 0 < d) (nz : 0 < ‖z‖)
    (eq : d • z = U w) (l : ℝ) :
    dist (l - -Real.log d, U.symm (normalize z)) (read w) = |l - Real.log ‖z‖| := by
  have n : ‖w‖ = d*‖z‖ := by
    rw [←U.norm_map w,←eq,norm_smul,Real.norm_of_nonneg pd.le]
  have e : U.symm (normalize z) = normalize w := by
    apply U.injective
    rw [LinearIsometryEquiv.apply_symm_apply,←normalize_smul_of_pos pd z,eq]
    rw [NormedSpace.normalize,NormedSpace.normalize,map_smul,U.norm_map]
  rw [read,Prod.dist_eq,e,dist_self,Real.dist_eq,n,Real.log_mul pd.ne' nz.ne',
    max_eq_left (abs_nonneg _)]
  congr 1
  ring

variable [FiniteDimensional ℝ E] {I U K : Set E} (c : Collar I U)
  {F G : Lift E} (f : F.forward U)

include c f in
theorem chord (hx : x ∈ I) (hy : y ∈ I)
    (positive : 0 < ‖F.value y - F.value x‖) :
    dist (back (F.motion x) (read (F.value y - F.value x)))
      (read ((y-x) - (‖y-x‖^2/2 : ℝ) • F.gradient x)) ≤ c.speed * ‖y-x‖ := by
  have hz := F.regular f (c.sub hx)
  have ht := F.regular f (c.sub hy)
  have e := F.displacement hz ht
  rw [F.den_eq (F.finite ht)] at e
  let l := Real.log ‖F.value y - F.value x‖
  apply (dist_triangle _ (l - F.height y,(F.orth x).symm (normalize (F.value y - F.value x))) _).trans
  have eq := read_scaled (F.orth x) (F.pos _) positive e l
  rw [show F.height y = -Real.log (F.weight (some y)) by rw [Lift.height,Lift.scale,Real.log_inv],
    eq,show l - Real.log ‖F.value y - F.value x‖ = 0 from sub_self _,abs_zero,add_zero]
  change dist (l - F.height x,(F.orth x).symm (normalize (F.value y - F.value x))) _ ≤ _
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Real.dist_eq,sub_sub_sub_cancel_left]
  simpa only [Lift.height,Lift.scale,Real.log_inv] using c.height_lipschitz F f hx hy

include c f in
theorem approximates (hx : x ∈ I) (hy : y ∈ I)
    (positive : 0 < ‖F.value y - F.value x‖)
    (small : c.stiff * dist y x ≤ 1) :
    dist (back (F.motion x) (read (F.value y - F.value x))) (read (y-x)) ≤
      (c.speed+c.stiff) * dist y x := by
  rw [dist_eq_norm] at small ⊢
  have live : 0 < ‖y-x‖ := norm_sub_pos_iff.mpr fun h => by
    rw [h,sub_self,norm_zero] at positive; exact (lt_irrefl _ positive)
  have p := c.stiff_pos
  have r := near (y := (y-x) - (‖y-x‖^2/2 : ℝ) • F.gradient x) live
    (show 0 ≤ c.stiff * ‖y-x‖/2 by positivity) (by linarith only [small])
  have close := r (by
    rw [dist_eq_norm,sub_sub_cancel,norm_smul,Real.norm_of_nonneg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (c.field_bound F f hx) (sq_nonneg ‖y-x‖)])
  rw [← dist_eq_norm]
  refine (dist_triangle _ _ _).trans ((add_le_add (chord c f hx hy positive)
    (dist_comm _ _ |>.trans_le close)).trans ?_)
  rw [dist_eq_norm]
  exact le_of_eq (by ring)

end Bearing
end CutOverlaps.Lorentz
end

/-! A common direction for all derivative spellings in one label, and a quantitative test for a single proposal. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
variable [FiniteDimensional ℝ E] {I U K : Set E} (c : Collar I U)
  {F G : Lift E} (f : F.forward U)

def signal (F G : Lift E) (x : E) := back (G.motion x) (read (delta F G x))

variable {t L : ℝ} (g : G.forward U)

include c f g in
theorem stable (sub : K ⊆ I) (hx : x ∈ K) (hy : y ∈ K)
    (u : 0 < L) (lip : SectionForm.regular K U L)
    (bound : bounded K F G (Core.heightDiff K F G))
    (pos : 0 < Core.heightDiff K F G) (good : Core.uniformOn K F G)
    (small : 2*L*t ≤ 1/2) (le : dist x y ≤ t) :
    dist (signal F G x) (signal F G y) ≤ (4*L+c.speed)*t := by
  have live : 0 < ‖delta F G x‖ := by linarith only [pos,good _ hx]
  have nn := dist_nonneg.trans le
  have obs : dist (delta F G x) (delta F G y) ≤ (2*L*t)*‖delta F G x‖ := by
    refine (lip _ _ f g _ bound x hx y hy).trans ?_
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (good _ hx) u.le) le dist_nonneg
      (by positivity)).trans_eq (by ring)
  apply (dist_triangle _ (back (G.motion y) (read (delta F G x))) _).trans
  have one : ‖(read (delta F G x)).2‖ = 1 := norm_normalize (norm_pos_iff.mp live)
  have h := (change_base c g (sub hx) (sub hy) one).trans
    (mul_le_mul_of_nonneg_left le c.speed_pos.le)
  rw [signal,signal,invariant]
  exact (add_le_add h (near live (by positivity) small obs)).trans_eq (by ring)

omit [FiniteDimensional ℝ E] in
theorem evaluated (g : G.forward U) (hx : x ∈ U) : G.value x = evaluate G.act x :=
  G.value_eq (G.eval_eq g hx)

omit [FiniteDimensional ℝ E] in
theorem compare_at {H : Lift E} (h : H.forward U) (g : G.forward U)
    (f : F.forward U) (hx : x ∈ U) :
    delta F G (H.value x) = (F*H).value x - (G*H).value x := by
  have mem := Pulse.value_in h hx
  rw [delta,←evaluated f mem,←evaluated g mem,
    Pulse.value_mul (H.regular h hx) (F.regular f mem),
    Pulse.value_mul (H.regular h hx) (G.regular g mem)]

include c f g in
theorem single {H : Lift E} (h : H.forward U) (hx : x ∈ I) (hy : y ∈ I)
    (live : 0 < ‖delta F G (H.value x)‖) (lo : 0 ≤ t) (hi : t ≤ 1/2)
    (short : dist y x ≤ t) (small : c.stiff*t ≤ 1)
    (hit : dist ((F*H).value x) ((G*H).value y) ≤ t * ‖delta F G (H.value x)‖) :
    dist (back (H.motion x) (signal F G (H.value x))) (read (y-x)) ≤
      (2+c.speed+c.stiff)*t := by
  have eq := compare_at h g f (c.sub hx)
  have close : dist (delta F G (H.value x)) ((G*H).value y - (G*H).value x) ≤
      t * ‖delta F G (H.value x)‖ := by
    rwa [eq,dist_sub_right,←eq]
  have positive : 0 < ‖(G*H).value y - (G*H).value x‖ := by
    have a := norm_sub_norm_le (delta F G (H.value x)) ((G*H).value y - (G*H).value x)
    rw [dist_eq_norm] at close
    linarith only [a,close,live,mul_le_mul_of_nonneg_right hi live.le]
  rw [signal,←reverse,←G.product_motion H (H.regular h (c.sub hx))
    (G.regular g (Pulse.value_in h (c.sub hx)))]
  have a := approximates c (G.forward_mul g h) hx hy positive
    ((mul_le_mul_of_nonneg_left short c.stiff_pos.le).trans small)
  refine (dist_triangle _ _ _).trans ((add_le_add
    ((invariant ((G*H).motion x) _ _).trans_le (near live lo hi close)) a).trans ?_)
  have z := add_pos c.speed_pos c.stiff_pos
  linarith only [mul_le_mul_of_nonneg_left short z.le]

end Bearing
end CutOverlaps.Lorentz
end

/-! Two accepted inputs in one small cell give a common directional observation. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
variable [FiniteDimensional ℝ E] {I U K : Set E} (c : Collar I U)
  {F G : Lift E} (f : F.forward U)

def Witness (K : Set E) (F G H : Lift E) (x y : E) (t : ℝ) : Prop :=
  y ∈ K ∧ 0 < dist y x ∧ dist y x ≤ t ∧
    dist ((F*H).value x) ((G*H).value y) ≤ t * ‖delta F G (H.value x)‖

structure Tight (K : Set E) (c : Collar I U) (F G : Lift E) (L t : ℝ) : Prop where
  sub : K ⊆ I
  first : F.forward U
  second : G.forward U
  Lpos : 0 < L
  lip : SectionForm.regular K U L
  bound : bounded K F G (Core.heightDiff K F G)
  live : 0 < Core.heightDiff K F G
  good : Core.uniformOn K F G
  pos : 0 < t
  small : t ≤ 1/2
  tame : 2*L*t ≤ 1/2
  localSize : c.stiff*t ≤ 1

def factor (c : Collar I U) (L : ℝ) := (4*L+c.speed) + (2+c.speed+c.stiff)

variable {c} {L t : ℝ} (fit : Tight K c F G L t)

include fit

omit [FiniteDimensional ℝ E] in
theorem Tight.nonzero (hx : x ∈ K) : 0 < ‖delta F G x‖ := by
  linarith only [fit.live,fit.good x hx]

theorem Tight.transport {H : Lift E} (h : H.forward U) (inv : H.forward K)
    (hx : x ∈ K) {u : E} (hu : u ∈ K) (le : dist u (H.value x) ≤ t)
    (e : Witness K F G H x y t) :
    dist (back (H.motion x) (signal F G u)) (read (y-x)) ≤ factor c L * t := by
  have land := Pulse.value_in inv hx
  have p := stable c fit.first fit.second fit.sub hu land fit.Lpos fit.lip fit.bound fit.live
    fit.good fit.tame le
  have q := single c fit.first fit.second h (fit.sub hx) (fit.sub e.1) (fit.nonzero land)
    fit.pos.le fit.small e.2.2.1 fit.localSize e.2.2.2
  exact (dist_triangle _ _ _).trans ((add_le_add ((invariant _ _ _).trans_le p) q).trans_eq
    (add_mul _ _ _).symm)

theorem Tight.compare {H H' : Lift E} {z u : E} (hu : u ∈ K) (hx : x ∈ K)
    (h : H.forward U) (inv : H.forward K) (le : dist u (H.value x) ≤ t)
    (h' : H'.forward U) (inv' : H'.forward K) (le' : dist u (H'.value x) ≤ t)
    (e : Witness K F G H x y t) (e' : Witness K F G H' x z t)
    (close : dist y z ≤ t * dist y x) :
    dist (back (H.motion x) (signal F G u)) (back (H'.motion x) (signal F G u)) ≤
      (2*factor c L + 2) * t := by
  have live : 0 < ‖y-x‖ := (e.2.1.trans_eq (dist_eq_norm _ _))
  have near := Bearing.near (y := z-x) live fit.pos.le fit.small (by
    rwa [dist_sub_right,←dist_eq_norm])
  have a := fit.transport h inv hx hu le e
  have b := fit.transport h' inv' hx hu le' e'
  refine (dist_triangle _ (read (y-x)) _).trans ((add_le_add a
    ((dist_triangle _ (read (z-x)) _).trans (add_le_add near ((dist_comm _ _).trans_le b)))).trans ?_)
  exact le_of_eq (by ring)

end Bearing
end CutOverlaps.Lorentz
end

/-! Unflagged mass of all derivative spellings which can be accepted in a given fine cell. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
open Angles
variable {A ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [FiniteDimensional ℝ E]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
  {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f} (ho : o ∈ Ω)
  {p : Process A} {e : OrthonormalBasis ι ℝ E} {α β L : ℝ} {k C M D : ℕ}
  {F G : Lift E} (m : Pulse.Marker q e p α β k C M)
local notation "K₀" => range (Core.point f o)
local notation "J₀" => Word A m.m
local notation "μ₀" => m.ν.map (block 0 m.m)

def cost (E ι : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] [LinearOrder ι] (D M : ℕ) (α : ℝ) :=
  (Motion.quota E ι D : ℝ) * tolerance (((Fintype.card ι:ℝ)-α)*M)

def marked (y : ↥q.I) : Set J₀ :=
  Angles.heavy μ₀ (m.guard.angle y) m.guard.label m.guard.t

include ho in
omit [Nonempty A] in
theorem cell_mass (fit : Tight K₀ q.c F G L (period M)) (d : 1 ≤ D)
    (size : 2*factor q.c L + 2 ≤ D)
    (x : ↥q.I) (hx : x.val ∈ K₀) (S : Set J₀) (B : Set E)
    (accept : ∀ w ∈ S, ∃ y ∈ B, Witness K₀ F G (Pulse.word f w) x.val y (period M))
    (narrow : ∀ y ∈ B, ∀ z ∈ B, dist y z ≤ period M * dist y x.val) :
    (μ₀).real (S \ marked m x) ≤ cost E ι D M α := by
  apply Listed.small _ (Set.toFinite S).measurableSet
  apply m.listed x S d
  intro w
  let u := (Pulse.word f w).value x.val
  have inside (v : J₀) : (Pulse.word f v).forward K₀ :=
    product_forward _ (q.range_forward ho) _
  have hu : u ∈ K₀ := Pulse.value_in (inside w) hx
  have close (v : J₀) (hv : v ∈ m.guard.label.atPoint w) :
      dist u ((Pulse.word f v).value x.val) ≤ period M :=
    (m.small w v hv _ x.property _ x.property).trans
      (TestGeometry.mesh_mono (by omega))
  have unit : ‖(signal F G u).2‖ = 1 := Bearing.unit _ (fit.nonzero hu)
  refine ⟨_,unit,?_⟩
  intro v hv t ht
  obtain ⟨y,hy,ey⟩ := accept v hv.2
  obtain ⟨z,hz,ez⟩ := accept t ht.2
  have res := fit.compare hu hx (Pulse.insideU q v) (inside v) (close v hv.1)
    (Pulse.insideU q t) (inside t) (close t ht.1) ey ez (narrow _ hy _ hz)
  exact detect _ _ _ (res.trans (mul_le_mul_of_nonneg_right size (period_pos _).le))

end Bearing
end CutOverlaps.Lorentz
end

/-! Count all admissible heavy children at a given coarse level. Distortion only affects the fixed prefactor. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Bearing
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
open Angles
variable {A ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [FiniteDimensional ℝ E]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
  {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f} (ho : o ∈ Ω)
  {p : Process A} {e : OrthonormalBasis ι ℝ E} {α β L : ℝ} {k C M D : ℕ}
  {F G : Lift E} (m : Pulse.Marker q e p α β k C M)
local notation "K₀" => range (Core.point f o)
local notation "J₀" => Word A m.m
local notation "μ₀" => m.ν.map (block 0 m.m)

variable [MeasurableSpace E] [BorelSpace E] {N R : ℕ} {T : Finset (Core.UnitVector E)}
local notation "d₀" => q.readings ho N T

omit [Nonempty ι] [MeasurableSpace E] [BorelSpace E] in
theorem cost_nn (D : ℕ) : 0 ≤ cost E ι D M α :=
  mul_nonneg (Nat.cast_nonneg _) (tolerance_pos _).le

omit [Nonempty A] in
theorem column (fit : Tight K₀ q.c F G L (period M)) (d : 1 ≤ D)
    (size : 2*factor q.c L + 2 ≤ D) (fine : Core.resolves T) (outer : q.c.constant ≤ R)
    (u l : ℕ) (t : ℝ) (x : Path A) (S : Set J₀)
    (accept : ∀ w ∈ S, ∃ z ∈ heavy p.law
        ((d₀).cell 0 (u+(M+l+1))) ((d₀).cell 0 u) t,
      Witness K₀ F G (Pulse.word f w) (Core.point f o x) (Core.point f o z) (period M) ∧
      period (u+l) ≤ dist (Core.point f o z) (Core.point f o x) ∧
      dist (Core.point f o z) (Core.point f o x) ≤ period u) :
    (μ₀).real (S \ marked m ⟨_,q.member ho x⟩) * tolerance t ≤
      boxes (Core.Short A N × ↥T) R * cost E ι D M α := by
  let a := Core.point f o x
  let X := (d₀).cell 0 (u+(M+l+1))
  let B (V : Set (Path A)) := {y | ∃ z, X.atPoint z = V ∧
    y = Core.point f o z ∧ period (u+l) ≤ dist y a}
  let W (V : Set (Path A)) := {w : J₀ | ∃ y ∈ B V,
    Witness K₀ F G (Pulse.word f w) a y (period M)}
  let bad := marked m ⟨_,q.member ho x⟩
  obtain ⟨list,count,cover⟩ := heavy_near p d₀ u (M+l+1) R x t
  have sub : S \ bad ⊆ ⋃ V ∈ list, W V \ bad := by
    rintro w ⟨hw,hb⟩
    obtain ⟨z,hz,ok,lo,hi⟩ := accept w hw
    have entry := cover z hz (fun j => (q.grid_coordinate ho N T x z j).trans
      (mul_le_mul outer ((dist_comm _ _).trans_le hi) dist_nonneg (Nat.cast_nonneg _)))
    exact mem_iUnion₂.mpr ⟨X.atPoint z,entry,⟨_,⟨z,rfl,rfl,lo⟩,ok⟩,hb⟩
  have pay (V : Set (Path A)) (_ : V ∈ list) : (μ₀).real (W V \ bad) ≤ cost E ι D M α := by
    apply cell_mass ho m fit d size ⟨_,q.member ho x⟩ (mem_range_self _) (W V) (B V) (fun _ h => h)
    rintro _ ⟨z,hz,rfl,lower⟩ _ ⟨y,hy,rfl,_⟩
    have sm : y ∈ X.atPoint z := by rw [hz,←hy]; exact X.mem _
    refine (q.near_grid ho fine N _ sm).trans ?_
    rw [show u+(M+l+1) = M+(u+l)+1 by omega,←Phase.finer,period_add]
    exact mul_le_mul_of_nonneg_left lower (period_pos _).le
  have h := (measureReal_mono sub (measure_ne_top (μ₀) _)).trans ((measureReal_biUnion_finset_le list
    (fun V => W V \ bad)).trans (Finset.sum_le_sum pay))
  rw [Finset.sum_const,nsmul_eq_mul] at h
  apply (mul_le_mul_of_nonneg_right h (tolerance_pos t).le).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right count (cost_nn D)

end Bearing
end CutOverlaps.Lorentz
end
