import CutOverlaps.JunctionArcLaw
import CutOverlaps.JunctionExchange
import CutOverlaps.JunctionJointCost
import CutOverlaps.RotationOrbit

/-! The closed rotation hull preserves the actual carrier direction and the quotient in the original space. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace ArcTest
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Cone Offer Sieve Forecast LocalRatio Bind Regular
variable {K A E : Type*} [Fintype K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {e : E ≃ₗᵢ[ℝ] Space K} {W V : Submodule ℝ E} {v : E}
open Similarities Contact

def chart (e : E ≃ₗᵢ[ℝ] Space K) (V : Submodule ℝ E) : Plane K :=
  V.comap e.symm.toLinearEquiv.toLinearMap

omit [FiniteDimensional ℝ E] in
theorem chart_mem : e v ∈ chart e V ↔ v ∈ V := by
  change e.symm (e v) ∈ V ↔ _
  rw [e.symm_apply_apply]

omit [FiniteDimensional ℝ E] in
theorem chart_orth (hv : v ∈ Vᗮ) : e v ∈ (chart e V)ᗮ := by
  apply ((chart e V).mem_orthogonal' _).mpr
  intro x hx
  change e.symm x ∈ V at hx
  rw [← e.apply_symm_apply x,e.inner_map_map]
  exact (V.mem_orthogonal' _).mp hv _ hx

omit [FiniteDimensional ℝ E] in
theorem keep {s : A → RatioMark K} {P : Plane K} (ok : invariant s P)
    {U : Turn K} (hu : U ∈ hull s) {x : Space K} (hx : x ∈ P) : U x ∈ P := by
  have cont : Continuous (fun Q : Turn K => Q x) :=
    (matrix_isometry (K := K)).continuous.clm_apply continuous_const
  have cl : IsClosed {Q : Turn K | Q x ∈ P} :=
    P.closed_of_finiteDimensional.preimage cont
  exact closure_minimal (s := (Nearby.generated s : Set (Turn K)))
    (fun _ h => Nearby.closed_plane ok h _ hx) cl hu

variable [MeasurableSpace A] {p : Law A} [MeasurableSpace E] {S : Similarities A E}

omit [FiniteDimensional ℝ E] in
theorem chart_inv (e : E ≃ₗᵢ[ℝ] Space K) (w : S.stable p W) :
    invariant (marker S e) (chart e W) := by
  intro i x hx
  let U := (marker S e i).unitaryPart
  have rev : ∀ x ∈ chart e W, U.symm x ∈ chart e W := by
    intro z hz
    have a : S.unturn [i] (e.symm z) ∈ W := by
      rw [S.unturn_mem,fixed_word w]; exact hz
    have b := (chart_mem (e := e)).mpr a
    rw [reverse_letter,e.apply_symm_apply] at b
    exact b
  exact reverse_inclusion _ U.symm rev x hx

end ArcTest
end CutOverlaps.History.Junction
end

/-! The line must live in the carrier, even if the ambient similarities act nontrivially outside it. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace ArcTest
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Cone Offer Sieve Forecast LocalRatio Bind Regular
variable {K A E : Type*} [Fintype K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {e : E ≃ₗᵢ[ℝ] Space K} {W V : Submodule ℝ E} {v : E}
open Similarities Contact
variable [MeasurableSpace A] {p : Law A} [MeasurableSpace E] {S : Similarities A E}

variable {s : A → RatioMark K} {Q : Turn K} {θ : Space K}

omit [FiniteDimensional ℝ E] [MeasurableSpace A] in
theorem inside (s : A → RatioMark K) : CompactTurn.kernel s ≤ hull s := by
  unfold CompactTurn.kernel derived
  refine Subgroup.topologicalClosure_minimal _ ?_ (Subgroup.isClosed_topologicalClosure _)
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  have a := CompactTurn.within (hull s) hx
  have b := CompactTurn.within (hull s) hy
  exact (hull s).mul_mem ((hull s).mul_mem ((hull s).mul_mem a b)
    ((hull s).inv_mem a)) ((hull s).inv_mem b)

def field (p : Law A) (S : Similarities A E) (W : Submodule ℝ E) :=
  (S.carrier p).direction ⊓ Wᗮ

variable [BorelSpace E] [Countable A] [MeasurableSingletonClass A]

theorem zone (d : IntegrableWords p S) (w : S.stable p W)
    (q : Q ∈ hull (marker S e)) (hv : v ∈ field p S W) :
    e.symm (Q (e v)) ∈ field p S W := by
  refine ⟨keep (chart_inv e d.carrier_stable) q (chart_mem.mpr hv.1),?_⟩
  have hr := keep (inv_orthogonal (chart_inv e w)) q (chart_orth hv.2)
  apply (W.mem_orthogonal' _).mpr
  intro x hx
  rw [← e.inner_map_map,e.apply_symm_apply]
  exact ((chart e W).mem_orthogonal' _).mp hr _ (chart_mem.mpr hx)

end ArcTest
end CutOverlaps.History.Junction
end

/-! Project the tangent, leaving the actual sampled vectors unchanged. The projected direction is allowed to vanish. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace ArcTest
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Cone Offer Sieve Forecast LocalRatio Bind Regular
variable {K A E : Type*} [Fintype K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {e : E ≃ₗᵢ[ℝ] Space K} {W V : Submodule ℝ E} {v : E}
open Similarities Contact

omit [FiniteDimensional ℝ E] in
theorem still (s : A → RatioMark K) (U : Plane K) :
    Ledger.Still s (Rotor.core (CompactTurn.kernel s) U) := by
  intro Q h x hx
  rw [Rotor.normal] at hx
  obtain ⟨r,pr,fix⟩ := Rotor.fixed_iff.mp hx.2
  apply Center.local_global (kernel_connected s) (fun V => V x) pr _ h
  intro g hg he z _
  exact congrArg z (fix g hg he)

theorem transverse (W P : Submodule ℝ E) (v : E) :
    ∃ L : Submodule ℝ E, Module.finrank ℝ L ≤ 1 ∧ L ≤ P ∧
      ∀ x ∈ P, ∀ a : ℝ, ‖proj (W ⊔ L) x‖ ≤ ‖x - a • v‖ := by
  let z := P.starProjection v
  refine ⟨Submodule.span ℝ {z},?_,(Submodule.span_singleton_le_iff_mem z P).mpr
    (P.starProjection_apply_mem v),?_⟩
  · by_cases h : z = 0
    · rw [h,Submodule.span_zero_singleton]; simp
    exact (finrank_span_singleton h).le
  intro x hx a
  have hz : a • z ∈ W ⊔ Submodule.span ℝ {z} :=
    (show Submodule.span ℝ {z} ≤ W ⊔ _ from le_sup_right)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  apply (projection_le x hz).trans
  have le := P.norm_starProjection_apply_le (x - a • v)
  rw [map_sub,Submodule.starProjection_eq_self_iff.mpr hx,map_smul] at le
  exact le

def depth (h : ℕ) := h * Real.log 2

theorem depth_top : Tendsto depth atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num))

theorem tol_exp (x : ℝ) : tolerance x = Real.exp (-(x*Real.log 2)) := by
  rw [tolerance,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  ring_nf

theorem depth_one (h : ℕ) : Real.exp (-depth h) = period h := (tol_exp _).symm

theorem depth_two (h : ℕ) : Real.exp (-(2*depth h)) = period (h+h) := by
  rw [period,tol_exp,Nat.cast_add,depth]
  ring_nf

theorem enough (δ : ℝ) (h : ℕ) :
    Real.exp ((1-2*δ)*depth h) ≤ (Orbit.steps (2*δ) h : ℝ) := by
  unfold Orbit.steps
  apply le_trans _ (Nat.le_ceil _)
  rw [tol_exp,Real.exp_neg,inv_inv,depth,mul_assoc]

end ArcTest
end CutOverlaps.History.Junction
end

/-! Every common left rotation of a sampled arc has the required line and the required separation. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace ArcTest
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Cone Offer Sieve Forecast LocalRatio Bind Regular
variable {K A E : Type*} [Fintype K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {e : E ≃ₗᵢ[ℝ] Space K} {W V : Submodule ℝ E} {v : E}
open Similarities Contact
variable [MeasurableSpace A] {p : Law A} [MeasurableSpace E] {S : Similarities A E}

variable {s : A → RatioMark K} {Q : Turn K} {θ : Space K}
variable [BorelSpace E] [Countable A] [MeasurableSingletonClass A]
    {h w : ℕ} {ε δ R C B : ℝ}

def around (e : E ≃ₗᵢ[ℝ] Space K) (Q : Turn K) (v : E) (U : Turn K) : E :=
  e.symm (Q (U (e v)))

theorem columns (d : IntegrableWords p S) (stable : S.stable p W)
    (hv : v ∈ field p S W) (size : ‖v‖ ≤ R) (large : 1+C ≤ R)
    (pc : 0 < C) (line : 10*B+10 ≤ 2*((w+2:ℕ):ℝ))
    {U : Fin (Orbit.steps ε h) → Turn K}
    (q : Orbit.Sample (CompactTurn.kernel (marker S e) : Set (Turn K)) (e v) θ
      h ε (Orbit.gap C w) C U) (hq : Q ∈ hull (marker S e)) :
    Flight.Columns S p W R B (depth h) (around e Q v ∘ U) := by
  let z := e.symm (Q (e v))
  obtain ⟨L,rank,sub,le⟩ := transverse W (field p S W) (e.symm (Q θ))
  refine ⟨⟨z,?_,L,rank,sub,?_⟩,?_⟩
  · simpa only [z,e.symm.norm_map,Q.norm_map,e.norm_map] using size
  · intro i
    have nz : z ∈ field p S W := zone d stable hq hv
    have ni : around e Q v (U i) ∈ field p S W :=
      zone d stable ((hull _).mul_mem hq (inside _ (q.allowed i))) hv
    rw [Function.comp_apply,depth_one,depth_two]
    constructor
    · unfold around z
      rw [← dist_eq_norm,e.symm.isometry.dist_eq,Q.isometry.dist_eq,dist_comm]
      exact (q.length pc i).trans (mul_le_mul_of_nonneg_right large (period_pos _).le)
    apply (le _ ((field p S W).sub_mem ni nz) (Orbit.offset (Orbit.gap C w) h i)).trans
    unfold around z
    rw [sub_sub,←map_smul,←map_smul,←map_add,←map_add,←dist_eq_norm,
      e.symm.isometry.dist_eq,Q.isometry.dist_eq,dist_comm]
    exact (q.near i).trans (mul_le_mul_of_nonneg_right (by linarith only [large]) (period_pos _).le)
  intro i j hij
  simp only [depth_two,Function.comp_apply,around,e.symm.isometry.dist_eq,Q.isometry.dist_eq]
  exact (mul_le_mul_of_nonneg_right line (period_pos _).le).trans (q.apart pc hij).le

end ArcTest
end CutOverlaps.History.Junction
end

/-! Sample a finite arc in the quotient before any of the outer rotations are chosen. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace ArcTest
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Cone Offer Sieve Forecast LocalRatio Bind Regular
variable {K A E : Type*} [Fintype K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {e : E ≃ₗᵢ[ℝ] Space K} {W V : Submodule ℝ E} {v : E}
open Similarities Contact
variable [MeasurableSpace A] {p : Law A} [MeasurableSpace E] {S : Similarities A E}

variable {s : A → RatioMark K} {Q : Turn K} {θ : Space K}
variable [BorelSpace E] [Countable A] [MeasurableSingletonClass A]
    {h w : ℕ} {ε δ R C B : ℝ}
variable {n m : ℕ} {η t : ℝ} {f : Word A n → ℝ}

def split (s : A → RatioMark K) (V : Plane K) := Rotor.core (CompactTurn.kernel s) V

def speed (S : Similarities A E) (e : E ≃ₗᵢ[ℝ] Space K) (W : Submodule ℝ E) (v : E) :=
  ‖active (split (marker S e) (chart e W)) (e v)‖

def Fan (p : Law A) (S : Similarities A E) (e : E ≃ₗᵢ[ℝ] Space K) (W : Submodule ℝ E)
    (δ R B : ℝ) (h : ℕ) (v : E) :=
  ∃ (m : ℕ) (U : Fin m → CompactTurn.kernel (marker S e)),
    Real.exp ((1-2*δ)*depth h) ≤ (m:ℝ) ∧
    ∀ Q ∈ hull (marker S e), Flight.Columns S p W R B (depth h)
      (fun i => around e Q v (U i).val)

theorem fans (d : IntegrableWords p S) (stable : S.stable p W) (e : E ≃ₗᵢ[ℝ] Space K)
    {D : ℝ} (pd : 0 < D) (pe : 0 < δ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ B : ℝ, ∀ᶠ h : ℕ in atTop,
      ∀ v ∈ field p S W, ‖v‖ ≤ D → tolerance (δ*h) ≤ speed S e W v →
      Fan p S e W δ R B h v := by
  let s := marker S e
  obtain ⟨C,pc,good⟩ := Orbit.sample (Rotor.tangent (kernel_compact s) (chart e W))
    pd (show 0 < 2*δ by positivity)
  refine ⟨D+1+C,by linarith,fun B => ?_⟩
  obtain ⟨w,hi⟩ := exists_nat_gt (10*B+10)
  filter_upwards [good _ (Orbit.gap_pos pc w)] with h step v hv vd vs
  have big : tolerance (2*δ/2*h) ≤ speed S e W v := by rwa [show 2*δ/2 = δ by ring]
  obtain ⟨θ,U,q⟩ := step (e v) (chart_orth hv.2) (by rwa [e.norm_map]) big
  refine ⟨_,fun i => ⟨U i,q.allowed i⟩,enough δ h,fun Q hq => ?_⟩
  apply columns d stable hv _ _ pc _ q hq
  · linarith
  · linarith
  · push_cast
    linarith only [hi,Nat.cast_nonneg (α := ℝ) w]

end ArcTest
end CutOverlaps.History.Junction
end

/-! Inversion moves a common left correction in the rotation into the required position in the test vector. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace ArcTest
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Cone Offer Sieve Forecast LocalRatio Bind Regular
variable {K A E : Type*} [Fintype K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {e : E ≃ₗᵢ[ℝ] Space K} {W V : Submodule ℝ E} {v : E}
open Similarities Contact
variable [MeasurableSpace A] {p : Law A} [MeasurableSpace E] {S : Similarities A E}

variable {s : A → RatioMark K} {Q : Turn K} {θ : Space K}
variable [BorelSpace E] [Countable A] [MeasurableSingletonClass A]
    {h w : ℕ} {ε δ R C B : ℝ}
variable {n m : ℕ} {η t : ℝ} {f : Word A n → ℝ}

def slide (e : E ≃ₗᵢ[ℝ] Space K) (T : Turn K) (v : E) (U : Turn K) : E :=
  e.symm (T (U⁻¹ (e v)))

omit [BorelSpace E] [Countable A] [MeasurableSingletonClass A] [FiniteDimensional ℝ E]
    [MeasurableSpace A] [MeasurableSpace E] in
theorem slid {U V G X T : Turn K} (near : dist U (G⁻¹ * X * V) ≤ t)
    (e : E ≃ₗᵢ[ℝ] Space K) (v : E) :
    dist (slide e T v U) (around e (T * V⁻¹ * X⁻¹) v G) ≤ t * ‖v‖ := by
  have cmp := Rotor.gap_eval U⁻¹ (G⁻¹ * X * V)⁻¹ (e v)
  rw [←dist_gap,CompactTurn.inverse,e.norm_map,←dist_eq_norm] at cmp
  rw [mul_inv_rev,mul_inv_rev,inv_inv] at cmp
  rw [slide,around,e.symm.isometry.dist_eq]
  change dist (T _) (T _) ≤ _
  rw [T.isometry.dist_eq]
  exact cmp.trans (mul_le_mul_of_nonneg_right near (norm_nonneg _))

omit [BorelSpace E] [Countable A] [MeasurableSingletonClass A] in
theorem price_of_fan (fan : Fan p S e W δ R B h v)
    {T : Turn K} (ht : T ∈ hull (marker S e))
    (cap : ∀ d : ℝ, ∃ G : E → ℝ, (∀ z, 0 ≤ G z) ∧
      (∀ m : ℕ, Real.exp ((1-2*δ)*depth h) ≤ (m:ℝ) → ∀ u : Fin m → E,
        Flight.Columns S p W R B (depth h) u → ∑ j, G (u j) ≤ m*η) ∧
      ∀ w : Word A n, (readWord (marker S e) w).ratio = d → ∀ z,
        dist (slide e T v (readWord (marker S e) w).unitaryPart) z ≤ t*‖v‖ → f w ≤ G z) :
    ArcPrice (marker S e) t η f := by
  intro d V hv
  obtain ⟨G,nn,bd,ok⟩ := cap d
  obtain ⟨m,U,many,good⟩ := fan
  have pm : 0 < (m:ℝ) := (Real.exp_pos _).trans_le many
  refine ⟨m,U,Nat.cast_pos.mp pm,fun x => ?_⟩
  let Q := T * V⁻¹ * x.val⁻¹
  have hq : Q ∈ hull (marker S e) := (hull _).mul_mem
    ((hull _).mul_mem ht ((hull _).inv_mem hv)) ((hull _).inv_mem (inside _ x.property))
  exact ⟨fun i => G (around e Q v (U i).val),fun _ => nn _,bd _ many _ (good Q hq),
    fun w r i close => ok w r _ (slid (G := (U i).val) (X := x.val) (V := V) close e v)⟩

end ArcTest
end CutOverlaps.History.Junction
end

/-! The two stopping times supply a list for every value of the remaining loss. Use a slack mesh to absorb rotation discretization. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace ArcTest
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Cone Offer Sieve Forecast LocalRatio Bind Regular
variable {K A E : Type*} [Fintype K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {e : E ≃ₗᵢ[ℝ] Space K} {W V : Submodule ℝ E} {v : E}
open Similarities Contact
variable [MeasurableSpace A] {p : Law A} [MeasurableSpace E] {S : Similarities A E}

variable {s : A → RatioMark K} {Q : Turn K} {θ : Space K}
variable [BorelSpace E] [Countable A] [MeasurableSingletonClass A]
    {h w : ℕ} {ε δ R C B : ℝ}
variable {n m : ℕ} {η t : ℝ} {f : Word A n → ℝ}

open Flight

structure Lists (p : Law A) (S : Similarities A E) (W : Submodule ℝ E)
    (h : ℕ) (δ R B γ η : ℝ) where
  first : ℝ → Set E
  second : ℝ → Set E
  good : ℝ → Set (Path A)
  regular : ∀ a, MeasurableSet (good a)
  hit : ∀ a, p.μ.real {x | blown S W a x ∉ first a} ≤ γ
  high : ∀ a, p.μ.real (good a)ᶜ ≤ γ
  false_hit : ∀ a v, p.μ.real {x | blown S W a x ∉ second a ∧
    blown S W a x + v ∈ thick (first a) (B * period (h+h))} ≤ η
  arc : ∀ a, 0 ≤ a → ∀ m : ℕ, Real.exp ((1-2*δ)*depth h) ≤ (m:ℝ) → ∀ u : Fin m → E,
    Columns S p W R B (depth h) u →
    ∑ i, p.μ.real {x | x ∈ good a ∧
      blown S W a x + u i ∈ thick (second a) (B * period (h+h))} ≤ m*η

omit [Countable A] [MeasurableSingletonClass A] [BorelSpace E] in
theorem lists (spec : Flight.ArcTest S p W) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ R B γ : ℝ, 1 ≤ R → 1 ≤ B → 0 < γ →
      ∀ᶠ h : ℕ in atTop, Nonempty (Lists p S W h δ R B γ (tolerance (c*h))) := by
  obtain ⟨δ,c,pd,pc,good⟩ := spec
  refine ⟨δ,c,pd,pc,fun R B γ pr pb pg => ?_⟩
  filter_upwards [depth_top.eventually (good R B γ pr pb pg)] with h ready
  have all (a : ℝ) := ready (max a 0) (le_max_right _ _)
  choose U V D mu mv md first high off arc using all
  refine ⟨⟨fun a => if 0 ≤ a then U a else univ,fun a => if 0 ≤ a then V a else univ,
    fun a => if 0 ≤ a then D a else univ,?_,?_,?_,?_,?_⟩⟩
  · intro a
    dsimp only
    split
    · exact md a
    · exact MeasurableSet.univ
  · intro a
    by_cases ha : 0 ≤ a
    · simpa only [if_pos ha,max_eq_left ha] using first a
    simp [ha,pg.le]
  · intro a
    dsimp only
    split
    · exact high a
    · simp [pg.le]
  · intro a y
    by_cases ha : 0 ≤ a
    · have use := off a y
      rw [depth_two] at use
      simpa only [if_pos ha,max_eq_left ha,tol_exp,depth,mul_assoc] using use
    simp [ha,(tolerance_pos _).le]
  intro a ha m pm u col
  have use := arc a m pm u col
  rw [depth_two] at use
  simpa only [if_pos ha,max_eq_left ha,tol_exp,depth,mul_assoc] using use

end ArcTest
end CutOverlaps.History.Junction
end

/-! Only the common deletion occurs under the rotation average. A one-mesh enlargement suffices for every word. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace ENNReal
namespace CutOverlaps.History.Junction
namespace ArcTest
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Cone Offer Sieve Forecast LocalRatio Bind Regular
variable {K A E : Type*} [Fintype K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {e : E ≃ₗᵢ[ℝ] Space K} {W V : Submodule ℝ E} {v : E}
open Similarities Contact
variable [MeasurableSpace A] {p : Law A} [MeasurableSpace E] {S : Similarities A E}

variable {s : A → RatioMark K} {Q : Turn K} {θ : Space K}
variable [BorelSpace E] [Countable A] [MeasurableSingletonClass A]
    {h w : ℕ} {ε δ R C B : ℝ}
variable {n m : ℕ} {η t : ℝ} {f : Word A n → ℝ}
variable {γ : ℝ}
open Flight

omit [BorelSpace E] [Countable A] [MeasurableSingletonClass A] in
theorem averaged (L : Lists p S W h δ R B γ η)
    {ν : Measure (Word A n)} (tests : Tests (marker S e) t ν)
    (fan : Fan p S e W δ R B h v) (small : t*‖v‖ ≤ period (h+h))
    {T : Turn K} (ht : T ∈ hull (marker S e))
    (a : ℝ → ℝ) (pa : ∀ d, 0 ≤ a d) (F : Word A n → Set (Path A))
    (bad : ∀ u, ∀ x ∈ F u, let z := a (readWord (marker S e) u).ratio
      x ∈ L.good z ∧ blown S W z x + slide e T v (readWord (marker S e) u).unitaryPart ∈
        thick (L.second z) ((B-1) * period (h+h))) :
    (∫ w, p.μ.real (F w) ∂ν) ≤ 5/2*η := by
  apply tests _ (fun w => by rw [abs_of_nonneg measureReal_nonneg]; exact (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ) _
  apply price_of_fan fan ht
  intro d
  let G (z : E) := p.μ.real {x | x ∈ L.good (a d) ∧
    blown S W (a d) x + z ∈ thick (L.second (a d)) (B * period (h+h))}
  refine ⟨G,fun _ => measureReal_nonneg,L.arc _ (pa d),?_⟩
  intro u eq z close
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx
  have ok := bad u x hx
  rw [eq] at ok
  obtain ⟨gx,y,hy,dy⟩ := ok
  refine ⟨gx,y,hy,?_⟩
  apply (dist_triangle _ (blown S W (a d) x + slide e T v (readWord (marker S e) u).unitaryPart) y).trans_lt
  rw [dist_add_left,dist_comm z]
  exact (add_lt_add_of_le_of_lt (close.trans small) dy).trans_eq (by ring)

end ArcTest
end CutOverlaps.History.Junction
end
