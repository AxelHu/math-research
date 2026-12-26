import CutOverlaps.JunctionExtraction
import CutOverlaps.JunctionJitter

/-! A single measurable exception enforces both regularity and rigidity.
No measurability of the universally quantified rigidity predicate is required. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

omit [BorelSpace E] in
theorem usable (h : p.pasts.real {y | ¬Rigid p S W t c C δ y} ≤ ε) :
    ∃ G : Set (Path A), MeasurableSet G ∧ p.μ.real G ≤ ε ∧
      ∀ x ∉ G, Regular p (past x) ∧ Rigid p S W t c C δ (past x) := by
  let U := {y | ¬Regular p y}
  let H := {y | ¬Rigid p S W t c C δ y}
  let B := toMeasurable p.pasts (U ∪ H)
  have m : MeasurableSet B := measurableSet_toMeasurable _ _
  have f : MeasurePreserving past p.μ p.pasts := ⟨past_m,rfl⟩
  refine ⟨past ⁻¹' B,past_m m,?_,?_⟩
  · rw [f.measureReal_preimage m.nullMeasurableSet,measureReal_def,
      show p.pasts B = p.pasts (U ∪ H) from measure_toMeasurable _]
    have u : p.pasts U = 0 := Clock.regular p
    refine (measureReal_union_le U H).trans ?_
    rw [measureReal_def (s := U),u,ENNReal.toReal_zero,zero_add]
    exact h
  intro x hx
  have a : past x ∉ U ∪ H := fun g => hx (subset_toMeasurable p.pasts _ g)
  exact ⟨not_not.mp (not_or.mp a).1,not_not.mp (not_or.mp a).2⟩

end Flight

end CutOverlaps.History.Junction
end

/-! A good terminal event prevents all paired suffixes from moving a
conditional row by a macroscopic displacement at the selected scale. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

def NoSwap (p : Law A) (S : Similarities A E) (W : Submodule ℝ E)
    (u B t c C α : ℝ) (L : ℕ) (G : Set (Path A)) : Prop :=
  ∀ x y : Path A, Bridge.collar L x = Bridge.collar L y →
    ∀ n, rear S n y ∈ Icc u (u+B) → ∀ z,
      Moved S p W u B t c C α (pastWord n x) (pastWord n y) z →
        x ∈ G ∨ y ∈ G

theorem excludeSwap {G H U : Set (Path A)} {L : ℕ}
    (r : ∀ x ∉ G, Regular p (past x) ∧ Rigid p S W (i*l+β) c C δ (past x))
    (s : ∀ x ∉ H, Applies p S W (grid E q u) u B l α i x)
    (v : ∀ x ∉ U, ∀ y ∉ U, Bridge.collar L x = Bridge.collar L y →
        CloseRows S (p.fresh (past x)) (p.fresh (past y)) σ α)
    (sig : σ ≤ α * Real.exp (-(i*l+β)))
    (co : Mesh.width E * (C+2*α) * Real.exp (-β) ≤ margin q)
    (fine : 2 * Mesh.width E * Real.exp (B+β-l) ≤ α)
    (big : Module.finrank ℝ E < (q:ℝ) * α) (step : Period q l)
    (cost : 7 * α ≤ δ) (pa : 0 < α) :
    NoSwap p S W u B (i*l+β) c C α L (G ∪ H ∪ U) := by
  intro x y e n len z h
  by_contra bad
  obtain ⟨bx,by'⟩ := not_or.mp bad
  obtain ⟨ax,ux⟩ := not_or.mp bx
  obtain ⟨ay,uy⟩ := not_or.mp by'
  obtain ⟨gx,hx⟩ := not_or.mp ax
  obtain ⟨gy,hy⟩ := not_or.mp ay
  obtain ⟨J,j,hz⟩ := h.axis
  obtain ⟨rx,qx⟩ := r _ gx
  apply qx J j z hz h.size
  exact h.travel rx (r _ gy).1 (s _ hx) (s _ hy) len (v _ ux _ uy e) (v _ uy _ ux e.symm)
    sig co fine big step cost pa

end Flight

end CutOverlaps.History.Junction
end

/-! One exceptional set for all backward suffixes, independent of any
finite family of candidate exchanges. The depth offset is bounded uniformly in u. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

def Inflexible (p : Law A) (S : Similarities A E) (W : Submodule ℝ E)
    (B c C ε : ℝ) : Prop :=
  ∃ (α T : ℝ) (L : ℕ), 0 < α ∧ 0 ≤ T ∧
    ∀ u, 0 ≤ u → ∃ t ∈ Icc (0:ℝ) T, ∃ G : Set (Path A),
      MeasurableSet G ∧ p.μ.real G ≤ ε ∧ NoSwap p S W u B t c C α L G

theorem inflexible (d : IntegrableWords p S) (w : S.stable p W)
    (lt : W < (S.carrier p).direction) (strict : S.StrictAt p W) (bridges : S.CommonPieces p)
    (pc : 0 < c) (pC : 0 ≤ C) (pe : 0 < ε) (pB : 0 ≤ B) :
    Inflexible p S W B c C ε := by
  have e : 0 < ε/3 := by positivity
  obtain ⟨δ,pd,h⟩ := rigid d w lt strict bridges pc pC e
  obtain ⟨T,th⟩ := eventually_atTop.1 h
  let α := δ/7
  have pa : 0 < α := by unfold α; positivity
  obtain ⟨q,M,β,l,pb,tb,pl,el,step,big,co,fine⟩ := parameters E B C T pa
  obtain ⟨N,s⟩ := universal d w pl el pa pB (fun j : Fin q => jitter E j) e
  let b := (N:ℝ)*l+β
  have nb : 0 ≤ b := by unfold b; positivity
  obtain ⟨L,U,mU,uU,v⟩ := close_rows d (mul_pos pa (Real.exp_pos (-b))) pa e
  refine ⟨α,b,L,pa,nb,fun u pu => ?_⟩
  obtain ⟨i,hi,H,mH,uH,g⟩ := s u pu
  have lo : β ≤ i*l+β := le_add_of_nonneg_left (by positivity)
  have up : (i:ℝ)*l+β ≤ b := add_le_add_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) pl.le) _
  obtain ⟨G,mG,uG,r⟩ := usable (th _ (tb.trans lo))
  refine ⟨i*l+β,⟨pb.trans lo,up⟩,G ∪ H ∪ U,(mG.union mH).union mU,?_,
    excludeSwap r g v ?_ co fine big step ?_ pa⟩
  · refine (measureReal_union_le _ _).trans ?_
    linarith only [measureReal_union_le (μ := p.μ) G H,uG,uH,uU]
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg up)) pa.le
  · unfold α
    linarith

end Flight

end CutOverlaps.History.Junction
end

/-! Every coded point lies in the carrier, including those of null paths:
the images of a fixed carrier point approximate every itinerary. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

open Views
variable {o : E} {r s : List A} {c₁ C₁ : ℝ} {T : ℝ}

omit [Nonempty A] in
theorem all_carrier (d : IntegrableWords p S) (po : o ∈ S.carrier p) (x : Path A) :
    S.Y x ∈ S.carrier p := by
  obtain ⟨R,_,bd,_,_⟩ := d.trapping o
  obtain ⟨a,h,_⟩ := crossings d
  have m := (S.carrier p).closed_of_finiteDimensional
  rw [←show (S.Y x ∈ (S.carrier p : Set E)) = (S.Y x ∈ S.carrier p) from rfl,
    ←m.closure_eq]
  refine Metric.mem_closure_iff.mpr (fun ε pe => ?_)
  have e := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const R
  rw [zero_mul] at e
  obtain ⟨b,u⟩ := (e.eventually_lt_const pe).exists
  let n := hit (front S) b x
  refine ⟨_,d.maps_carrier (chunk n x) po,?_⟩
  rw [S.code.iterate x n,S.multiply]
  refine lt_of_le_of_lt ?_ u
  apply mul_le_mul _ (bd _) dist_nonneg (Real.exp_pos _).le
  rw [←exp_cost]
  exact Real.exp_le_exp.mpr (neg_le_neg (h.here.reaches b x))

end Flight

end CutOverlaps.History.Junction
end

/-! Normalised differences of projected similarities. The action is
restricted to the direction of the actual affine carrier. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

open Views
variable {o : E} {r s : List A} {c₁ C₁ : ℝ} {T : ℝ}

def diff (S : Similarities A E) (W : Submodule ℝ E) (v₁ v₂ : List A) (x : E) :=
  place S W x v₁ - place S W x v₂

def slope (S : Similarities A E) (p : Law A) (W : Submodule ℝ E) (v₁ v₂ : List A) :=
  action S p W v₁ - action S p W v₂

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] in
theorem off (S : Similarities A E) (p : Law A) (W : Submodule ℝ E)
    (v₁ v₂ : List A) (z : E) (h : z ∈ (S.carrier p).directionᗮ) :
    slope S p W v₁ v₂ z = 0 := by
  simp only [slope,action,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
    ((S.carrier p).direction.starProjection_apply_eq_zero_iff).mpr h,map_zero,sub_self]

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] in
theorem affine {x y : E} (hx : x ∈ S.carrier p) (hy : y ∈ S.carrier p)
    (W : Submodule ℝ E) (v : List A) :
    action S p W v (x-y) = place S W x v - place S W y v := by
  have e : x-y ∈ (S.carrier p).direction := AffineSubspace.vsub_mem_direction hx hy
  rw [action,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    Submodule.starProjection_eq_self_iff.mpr e]
  change proj W ((Trip.factor S.ρ v)⁻¹ • (Trip.product S.f v).linear (x-y)) = _
  rw [S.word_linear,map_smul,map_sub,smul_sub]
  rfl

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] in
theorem affine_diff {x y : E} (hx : x ∈ S.carrier p) (hy : y ∈ S.carrier p)
    (W : Submodule ℝ E) (v₁ v₂ : List A) :
    diff S W v₁ v₂ x = diff S W v₁ v₂ y + slope S p W v₁ v₂ (x-y) := by
  rw [slope,ContinuousLinearMap.sub_apply,affine hx hy,affine hx hy,diff,diff]
  abel

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] in
theorem slope_dist {x y : E} (hx : x ∈ S.carrier p) (hy : y ∈ S.carrier p)
    (W : Submodule ℝ E) (o : E) (v₁ v₂ : List A) :
    dist (diff S W v₁ v₂ x) (diff S W v₁ v₂ y) ≤
      distance S p W o v₁ v₂ * dist x y := by
  rw [affine_diff hx hy,dist_eq_norm,add_sub_cancel_left,dist_eq_norm]
  exact ((slope S p W v₁ v₂).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end Flight

end CutOverlaps.History.Junction
end

/-! The exterior probe remains valid at the image of the fixed base
point by every sufficiently long eligible suffix. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

open Views
variable {o : E} {r s : List A} {c₁ C₁ : ℝ} {T : ℝ}

structure Trap (S : Similarities A E) (o : E) (R : ℝ) : Prop where
  pos : 1 ≤ R
  bound : ∀ x, dist (S.Y x) o ≤ R
  base : ∀ w, dist (points S.f w o) o ≤ R

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] in
theorem trap (d : IntegrableWords p S) (o : E) :
    ∃ R : ℝ, Trap S o R := by
  obtain ⟨R,h,b,g,_⟩ := d.trapping o
  refine ⟨R,h,b,fun w => g w o ?_⟩
  rw [dist_self]
  linarith only [h]

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] in
theorem distance_nn (S : Similarities A E) (p : Law A) (W : Submodule ℝ E)
    (o : E) (v₁ v₂ : List A) : 0 ≤ distance S p W o v₁ v₂ :=
  (norm_nonneg _).trans (le_max_left _ _)

omit [Nonempty A] in
theorem probe_hit (d : IntegrableWords p S) (po : o ∈ S.carrier p)
    (tr : Trap S o R) (small : R * Trip.factor S.ρ (chunk k x) ≤ c)
    (hit : 2*c*distance S p W o v₁ v₂ ≤ ‖diff S W v₁ v₂ (S.Y x)‖) :
    ‖diff S W v₁ v₂ (points S.f (chunk k x) o)‖ ∈
      Icc (c * distance S p W o v₁ v₂) ((1+R) * distance S p W o v₁ v₂) := by
  let y := points S.f (chunk k x) o
  let D := distance S p W o v₁ v₂
  have hy : y ∈ S.carrier p := d.maps_carrier _ po
  have pD : 0 ≤ D := distance_nn ..
  have a : dist (S.Y x) y ≤ c := by
    unfold y
    rw [S.code.iterate x k,S.multiply,mul_comm]
    exact (mul_le_mul_of_nonneg_right (tr.bound _) (Trip.factor_pos S.pos _).le).trans small
  constructor
  · have h := (slope_dist (all_carrier d po x) hy W o v₁ v₂).trans
      (mul_le_mul_of_nonneg_left a pD)
    rw [dist_eq_norm] at h
    linarith only [hit,h,norm_sub_norm_le (diff S W v₁ v₂ (S.Y x)) (diff S W v₁ v₂ y)]
  have h := (slope_dist hy po W o v₁ v₂).trans
    (mul_le_mul_of_nonneg_left (tr.base (chunk k x)) pD)
  rw [dist_eq_norm] at h
  have z : ‖diff S W v₁ v₂ o‖ ≤ D := le_max_left _ _
  linarith only [h,z,norm_sub_norm_le (diff S W v₁ v₂ y) (diff S W v₁ v₂ o)]

end Flight

end CutOverlaps.History.Junction
end

/-! Pull back the second base image through the first word. The
projected translation belongs to an admissible line when nonzero. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

open Views
variable {o : E} {r s : List A} {c₁ C₁ : ℝ} {T : ℝ}

omit [Nonempty A] in
theorem carrier_preimage (d : IntegrableWords p S) (v : List A) {x : E}
    (hx : x ∈ S.carrier p) : ∃ y ∈ S.carrier p, points S.f v y = x := by
  induction v generalizing x with
  | nil => exact ⟨x,hx,rfl⟩
  | cons a v ih =>
    rw [←d.preserves a] at hx
    obtain ⟨y,hy,e⟩ := AffineSubspace.mem_map.mp hx
    obtain ⟨z,hz,rfl⟩ := ih hy
    exact ⟨z,hz,e⟩

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] in
theorem pull_axis (w : S.stable p W) (po : o ∈ S.carrier p) {y : E}
    (hy : y ∈ S.carrier p) (nz : 0 < ‖proj W (y-o)‖) :
    ∃ J ∈ S.Lines p W, proj J (proj W (y-o)) = 0 := by
  let z := proj W (y-o)
  have hz : z ∈ (S.carrier p).direction := by
    unfold z
    rw [proj,Submodule.starProjection_orthogonal_val]
    exact (S.carrier p).direction.sub_mem (AffineSubspace.vsub_mem_direction hy po)
      (w.1 (W.starProjection_apply_mem _))
  have out : z ∉ W := by
    intro h
    have e : proj W z = z := identity_on (across W (y-o))
    rw [projection_kill.mpr h] at e
    exact (norm_pos_iff.mp nz) e.symm
  refine ⟨plus W z,⟨below,into w.1 hz,rank_step out⟩,projection_kill.mpr ?_⟩
  exact (le_sup_right : Submodule.span ℝ {z} ≤ W ⊔ Submodule.span ℝ {z})
    (Submodule.subset_span (mem_singleton _))

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] in
theorem pull_shift (w : S.stable p W) {y : E}
    (e : points S.f v₁ y = points S.f v₂ o) :
    ‖proj W (points S.f v₁ o) - proj W (points S.f v₂ o)‖ =
      Trip.factor S.ρ v₁ * ‖proj W (y-o)‖ := by
  rw [←e,←dist_eq_norm,step_word w.2,dist_comm,dist_eq_norm,map_sub]

end Flight

end CutOverlaps.History.Junction
end

/-! The normalized displacement at the suffix base determines the
length of the pulled translation. Its variation controls the residual rotation. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

open Views
variable {o : E} {r s : List A} {c₁ C₁ : ℝ} {T : ℝ}

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] in
omit [FiniteDimensional ℝ E] in
theorem apply_append (u v : List A) (x : E) :
    points S.f (u ++ v) x = points S.f u (points S.f v x) :=
  move_append _ _ _ _

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] in
theorem scaled_diff (eq : Trip.factor S.ρ v₁ = Trip.factor S.ρ v₂)
    (W : Submodule ℝ E) (x : E) :
    Trip.factor S.ρ v₁ • diff S W v₁ v₂ x =
      proj W (points S.f v₁ x) - proj W (points S.f v₂ x) := by
  rw [diff,place,place,←eq,smul_sub,smul_inv_smul₀ (Trip.factor_pos S.pos _).ne',
    smul_inv_smul₀ (Trip.factor_pos S.pos _).ne']

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] in
theorem pull_size (w : S.stable p W) {y : E}
    (e : points S.f (v₁++r) y = points S.f (v₂++r) o)
    (eq : Trip.factor S.ρ v₁ = Trip.factor S.ρ v₂) :
    ‖diff S W v₁ v₂ (points S.f r o)‖ = Trip.factor S.ρ r * ‖proj W (y-o)‖ := by
  have a := pull_shift w e
  rw [S.factor_append,mul_assoc,apply_append,apply_append,←scaled_diff eq,norm_smul,
    Real.norm_of_nonneg (Trip.factor_pos S.pos _).le] at a
  exact (mul_left_cancel₀ (Trip.factor_pos S.pos v₁).ne' a)

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] in
omit [FiniteDimensional ℝ E] in
theorem shift_identity (S : Similarities A E) {a b : E} (u : List A) :
    points S.f u (a+(b-o)) - points S.f u a =
      points S.f u b - points S.f u o := by
  rw [←S.word_linear,add_sub_cancel_left,S.word_linear]

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] in
theorem pull_error {y : E} (e : points S.f (v₁++r) y = points S.f (v₂++r) o)
    (eq : Trip.factor S.ρ v₁ = Trip.factor S.ρ v₂) (W : Submodule ℝ E) (x : E) :
    proj W (points S.f (v₁++r) (x+(y-o))) - proj W (points S.f (v₂++r) x) =
    Trip.factor S.ρ v₁ • (diff S W v₁ v₂ (points S.f r x) -
      diff S W v₁ v₂ (points S.f r o)) := by
  rw [smul_sub,scaled_diff eq,scaled_diff eq,←apply_append,←apply_append,←apply_append,←apply_append,←e]
  have f := congrArg (proj W) (shift_identity (o := o) (a := x) (b := y) S (v₁++r))
  rw [map_sub,map_sub] at f
  rw [sub_eq_iff_eq_add.mp f]
  abel

end Flight

end CutOverlaps.History.Junction
end

/-! The normalized angular error is bounded by the coefficient
distance times the radius of the invariant ball. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

open Views
variable {o : E} {r s : List A} {c₁ C₁ : ℝ} {T : ℝ}

omit [Nonempty A] in
theorem swap_error (d : IntegrableWords p S) (po : o ∈ S.carrier p)
    (tr : Trap S o R) {y : E} (e : points S.f (v₁++r) y = points S.f (v₂++r) o)
    (eq : Trip.factor S.ρ v₁ = Trip.factor S.ρ v₂)
    (low : distance S p W o v₁ v₂ * R ≤ α * Real.exp (-t)) (x : Path A) :
    dist (proj W (points S.f (v₁++r) (S.Y x+(y-o))))
      (proj W (points S.f (v₂++r) (S.Y x))) ≤
      Trip.factor S.ρ (v₁++r) * (α * Real.exp (-t)) := by
  rw [dist_eq_norm,pull_error e eq,norm_smul,Real.norm_of_nonneg (Trip.factor_pos S.pos _).le,
    ←dist_eq_norm,S.factor_append,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Trip.factor_pos S.pos _).le
  refine (slope_dist (d.maps_carrier r (all_carrier d po x)) (d.maps_carrier r po)
    W o v₁ v₂).trans ?_
  rw [S.multiply,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Trip.factor_pos S.pos _).le
  exact (mul_le_mul_of_nonneg_left (tr.bound _) (distance_nn ..)).trans low

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] in
theorem pair_error (w : S.stable p W) {z : E}
    (small : ∀ y, dist (proj W (points S.f v₁ (S.Y y+z)))
      (proj W (points S.f v₂ (S.Y y))) ≤ Trip.factor S.ρ v₁ * (α * Real.exp (-t)))
    (s : List A) (x y : Path A) :
    |dist (sent S W (s ++ v₁) x) (sent S W (s ++ v₂) y) -
      Trip.factor S.ρ (s ++ v₁) * dist (S.project W y + proj W z) (S.project W x)| ≤
      Trip.factor S.ρ (s ++ v₁) * (α * Real.exp (-t)) := by
  rw [project,project,←map_add,←step_word w.2,dist_comm (sent _ _ _ _)]
  apply (abs_dist_sub_le _ _ _).trans
  rw [dist_comm,sent,apply_append,apply_append,step_word w.2,S.factor_append,mul_assoc]
  exact mul_le_mul_of_nonneg_left (small _) (Trip.factor_pos S.pos _).le

end Flight

end CutOverlaps.History.Junction
end

/-! Finite-column form of the true-list, translated false-positive and arc estimates.
Here X uses the natural scale a. Every column family sees the same event D. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

open Views
variable {o : E} {r s : List A} {c₁ C₁ : ℝ} {T : ℝ}

def blown (S : Similarities A E) (W : Submodule ℝ E) (a : ℝ) (x : Path A) :=
  Real.exp a • S.project W x

def thick (U : Set E) (b : ℝ) : Set E := {y | ∃ z ∈ U, dist y z < b}

def Columns (S : Similarities A E) (p : Law A) (W : Submodule ℝ E)
    (R C h : ℝ) (v : Fin m → E) : Prop :=
  (∃ z : E, ‖z‖ ≤ R ∧ ∃ L : Submodule ℝ E, Module.finrank ℝ L ≤ 1 ∧
    L ≤ (S.carrier p).direction ⊓ Wᗮ ∧
    ∀ i, ‖v i - z‖ ≤ R * Real.exp (-h) ∧
      ‖proj (W ⊔ L) (v i - z)‖ ≤ R * Real.exp (-(2*h))) ∧
    ∀ i j, i ≠ j → (10*C+10) * Real.exp (-(2*h)) ≤ dist (v i) (v j)

def ArcTest (S : Similarities A E) (p : Law A) (W : Submodule ℝ E) : Prop :=
  ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
    ∀ R C γ : ℝ, 1 ≤ R → 1 ≤ C → 0 < γ → ∀ᶠ h : ℝ in atTop, ∀ a : ℝ, 0 ≤ a →
      ∃ (U V : Set E) (D : Set (Path A)), MeasurableSet U ∧ MeasurableSet V ∧
        MeasurableSet D ∧ p.μ.real {x | blown S W a x ∉ U} ≤ γ ∧ p.μ.real Dᶜ ≤ γ ∧
        (∀ v : E, p.μ.real {x | blown S W a x ∉ V ∧
          blown S W a x + v ∈ thick U (C * Real.exp (-(2*h)))} ≤ Real.exp (-(c*h))) ∧
        ∀ m : ℕ, Real.exp ((1-2*δ)*h) ≤ m → ∀ v : Fin m → E, Columns S p W R C h v →
          ∑ i, p.μ.real {x | x ∈ D ∧ blown S W a x + v i ∈ thick V (C * Real.exp (-(2*h)))} ≤
            m * Real.exp (-(c*h))

end Flight

end CutOverlaps.History.Junction
end
