import CutOverlaps.PairQuotientFrame

/-! Compare the projection convention with the literal vector-space
quotient of ℂ by a real subspace. Multiplication of induced maps
keeps precisely the same entropy cells, at every length. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.History.Sim.Frame
open Components Dictionary Dictionary.Transfer Dictionary.Past
open Dictionary.Past.Quotient Dictionary.Past.Dynamic Dictionary.Packet Module

variable {A : Type*} (q : Frame A) (real : q.real) {V : Plane (Fin 2)}

theorem kernel (x : Space (Fin 2)) : perpendicular V x = 0 ↔ x ∈ V := by
  refine ⟨fun zero => ?_,kills V⟩
  have split := split_plane V x
  rw [zero,zero_add] at split
  exact split ▸ V.starProjection_apply_mem x

theorem idempotent (V : Plane (Fin 2)) (x : Space (Fin 2)) :
    perpendicular V (perpendicular V x) = perpendicular V x :=
  Submodule.starProjection_eq_self_iff.mpr (Vᗮ.starProjection_apply_mem _)

include real in
theorem project_word (V : Plane (Fin 2)) (w : Path A) (n : ℕ)
    {x y : Space (Fin 2)} (same : perpendicular V x = perpendicular V y) :
    multiply (q.quotient V) (n+1) w x = perpendicular V (multiply q.letter (n+1) w y) := by
  have step (i : A) {x y : Space (Fin 2)} (same : perpendicular V x = perpendicular V y) :
      q.quotient V i x = perpendicular V (q.letter i y) := by
    change perpendicular V (q.factor i • x + q.translation i) = _
    rw [q.real_action real,map_add,map_add,map_smul,map_smul,same]
  induction n generalizing x y with
  | zero => exact step _ same
  | succ n ih =>
    change multiply (q.quotient V) (n+1) w (q.quotient V (w (n+1)) x) =
      perpendicular V (multiply q.letter (n+1) w (q.letter (w (n+1)) y))
    apply ih
    rw [step _ same,idempotent]

variable (W : Submodule ℝ ℂ)

def plane := W.map embed.toLinearEquiv.toLinearMap

theorem plane_surjective : Function.Surjective plane := by
  intro U
  exact ⟨U.comap embed.toLinearEquiv.toLinearMap,Submodule.map_comap_eq_of_surjective
    embed.surjective U⟩

theorem coset_eq (x y : ℂ) : W.mkQ x = W.mkQ y ↔
    perpendicular (plane W) (embed x) = perpendicular (plane W) (embed y) := by
  rw [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq,
    ←sub_eq_zero,←map_sub,←map_sub,kernel]
  exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,e⟩ => embed.injective e ▸ h⟩

def induced (i : A) : Function.End (ℂ ⧸ W) :=
  fun x => q.factor i • x + W.mkQ (q.b i)

include real in
theorem induced_step (i : A) (x : ℂ) :
    q.induced W i (W.mkQ x) = W.mkQ (q.map i x) := by
  change q.factor i • W.mkQ x + W.mkQ (q.b i) = _
  rw [←map_smul,←map_add,Complex.real_smul,q.signed real]
  rfl

include real in
theorem induced_word (n : ℕ) (w : Path A) (x : ℂ) :
    multiply (q.induced W) n w (W.mkQ x) = W.mkQ (composeMaps q.map n w x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change multiply (q.induced W) n w (q.induced W (w n) (W.mkQ x)) = _
    rw [q.induced_step real,ih]
    rfl

include real in
theorem induced_products (n : ℕ) (v w : Path A) :
    multiply (q.induced W) n v = multiply (q.induced W) n w ↔
      multiply (q.quotient (plane W)) n v = multiply (q.quotient (plane W)) n w := by
  cases n with
  | zero => exact iff_of_true rfl rfl
  | succ n =>
    have eq (x : ℂ) :
        multiply (q.induced W) (n+1) v (W.mkQ x) = multiply (q.induced W) (n+1) w (W.mkQ x) ↔
        multiply (q.quotient (plane W)) (n+1) v (embed x) =
          multiply (q.quotient (plane W)) (n+1) w (embed x) := by
      rw [q.induced_word real,q.induced_word real,coset_eq,
        q.project_word real _ v n (x := embed x) rfl,q.project_word real _ w n (x := embed x) rfl,
        q.product,q.product]
    constructor
    · intro h
      funext z
      obtain ⟨x,rfl⟩ := embed.surjective z
      exact (eq x).mp (congrFun h _)
    intro h
    funext z
    obtain ⟨x,rfl⟩ := W.mkQ_surjective z
    exact (eq x).mpr (congrFun h _)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

include real in
theorem induced_labels : productLabel (q.induced W) = productLabel (q.quotient (plane W)) := by
  funext n
  apply Cells.ext
  intro w
  ext v
  rw [product_eq,product_eq,q.induced_products real]

include real in
theorem induced_rate : rateOf (q.induced W) p = q.quotientRate p (plane W) := by
  have lim := rate_limit (q.induced W) p
  rw [q.induced_labels real] at lim
  exact tendsto_nhds_unique lim (rate_limit _ _)

end CutOverlaps.History.Sim.Frame