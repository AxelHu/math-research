import CutOverlaps.JunctionBackward
import CutOverlaps.JunctionDecoding

/-! Within a fixed root the original scalar and the fixed
linear action are exact. The tested annuli and the output
representative are therefore those of the original paper. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module
open Orbit Rotor Cells

universe u
variable {A : Type u} {E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [Fintype K]
variable {S : Similarities A E} {p : Law A} {e : E ≃ₗᵢ[ℝ] Space K}
variable {F : Plane K} {W : Submodule ℝ E} {o : E}
variable {n a t N C L : ℕ} {Ω : Type u}

open Layer
variable [Countable A] [MeasurableSingletonClass A] [FiniteDimensional ℝ E] [Nonempty A]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {R O : Cells Ω} {P ζ ε δ B κ low : ℝ} {M d offset : ℕ}

variable {w : Ω → Word A (t*a)} {D : Finset (Word A a)}
variable {m : Measurable w} {l : (Set.range w).Finite}
variable {G : Set (Word A (t*a))} {color : Word A (t*a) → Fin L}
variable {V : ℕ → Set (Word A (t*a))}

theorem exceptional_hit (μ : Measure Ω)
    (sub : ArcTest.chart e W ≤ F) (inv : invariant (Contact.marker S e) F)
    (still : Still (Contact.marker S e) F)
    (live : ∀ x, w x ∈ G)
    (cover : Flight.covers S p W o (1/8) (stretch K) G color V)
    (rc : R.refines (labels m l color))
    (rs : R.refines (labels m l (summary (Contact.marker S e) D))) (offset : ℕ) :
    Annulus.retained μ (labels m l id) R (moving S p W e o F w) (fixed S e o F w) offset
      (exceptional w V offset) := by
  intro j x y hy _ _ near fail
  have eq := ((labels_at m l _ x y).mp (rs x hy)).symm
  have band := band_of_close sub (ratio_of_summary eq)
    (action_of_summary sub inv still eq p) near fail
  exact cover.2 _ _ (live x) _ (live y) ((labels_at m l _ x y).mp (rc x hy)).symm band

theorem root_decode (po : o ∈ S.carrier p)
    (sub : ArcTest.chart e W ≤ F) (inv : invariant (Contact.marker S e) F)
    (still : Still (Contact.marker S e) F)
    (rs : R.refines (labels m l (summary (Contact.marker S e) D))) :
    ∀ x, ∀ y ∈ R.atPoint x,
      (∀ i, moving S p W e o F w i y = moving S p W e o F w i x) →
      (∀ i, fixed S e o F w i y = fixed S e o F w i x) →
      y ∈ (labels m l (observed S p W)).atPoint x := by
  intro x y hy my mx
  have eq := (labels_at m l _ x y).mp (rs x hy)
  exact (labels_at m l _ x y).mpr (decode po sub (ratio_of_summary eq)
    (action_of_summary sub inv still eq p) my mx)

end CutOverlaps.History.Junction.Ledger
end

/-! For every sufficiently long admissible sample, the finite
tree and the cost of the initial history account for the entire
observable. All constants have been chosen before the sample. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module
open Orbit Rotor Cells

universe u
variable {A : Type u} {E : Type*} {K : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [Fintype K]
variable {S : Similarities A E} {p : Law A} {e : E ≃ₗᵢ[ℝ] Space K}
variable {F : Plane K} {W : Submodule ℝ E} {o : E}
variable {n a t N C L : ℕ} {Ω : Type u}

open Layer
variable [Countable A] [MeasurableSingletonClass A] [FiniteDimensional ℝ E] [Nonempty A]

variable [BorelSpace E]
variable {c : WordCode p S N} {M : ℕ} {κ low ζ ε B ξ T : ℝ}
variable {D : Finset (Word A a)} {err : ℕ → ℝ}

def Price (S : Similarities A E) (p : Law A) (W : Submodule ℝ E)
    (K : Type*) [Fintype K] (o : E) (L : ℕ) (T ζ ε : ℝ) (err : ℕ → ℝ) (n : ℕ) :=
  Report.H p.μ (S.observable p W n) / n ≤
    Report.H p.μ (S.label W n) / n + coefficient K * ε + constant K o L / n + ζ*T + err n

theorem settle (data : IntegrableWords p S) (spell : FiniteSpelling c) (po : o ∈ S.carrier p)
    (sub : ArcTest.chart e W ≤ F) (inv : invariant (Contact.marker S e) F)
    (still : Still (Contact.marker S e) F) (nn : 0 ≤ T) (restore : Recover S p W T err)
    (half : ζ < 1/2) (pe : 0 < ε) (ha : 0 < a)
    (cheap : unit_cost p (Contact.marker S e) D ≤ ε * a)
    (hc : 0 < C) (pk : 0 < κ) (pm : 0 < M) (even : Even M)
    (many : 16 ≤ κ * M) (hr : 32 ≤ low) (L : ℕ) (B ξ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℕ in atTop,
      ∀ {G : Set (Word A (t*a))} {color : Word A (t*a) → Fin L} {V : ℕ → Set (Word A (t*a))},
        Flight.chosen c B ξ G → Flight.covers S p W o (1/8) (stretch K) G color V →
        (∀ s : Finset ℕ, ∑ i ∈ s, p.μ.real {x | MobiusOverlaps.Cuts.block 0 (t*a) x ∈ V i} ≤
          (δ/2) * ((t*a:ℕ):ℝ)) →
        Sample p S W e o F D t G color ζ ε C
          (degree (Fin N ⊕ Option K) (Option K) K C (⌈B⌉₊+1)) M κ low →
        Price S p W K o L T ζ ε err (t*a) := by
  obtain ⟨δ,pd,h⟩ := refinement.{_,_,u,0} (K × Option K) K
    ((D.card:ℝ)+1) pe hc pk pm even many hr
  refine ⟨δ,pd,?_⟩
  have large : Tendsto (fun t : ℕ => t*a) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.le_mul_of_pos_right t ha) tendsto_id
  filter_upwards [large.eventually h,eventually_gt_atTop 0] with t rule ht
  intro G color V chosen cover paid sample
  obtain ⟨Ω,meas,μ,prob,O,w,m,l,P,offset,hold,dom,live,small,mass,tests⟩ := sample
  have hp : 1/2 ≤ P := by linarith only [half,hold]
  have pos : 0 < P := by linarith only [hp]
  have r : (labels m l id).refines (labels m l id) := fun _ => Subset.rfl
  obtain ⟨R,ur,rc,rs,rn,my,mx,root⟩ := prepare data.paid m l pos dom cheap r sub o offset color
  obtain ⟨test,mi⟩ := tests R ur rc rs rn my mx
  have code : Copies.coded R (fixed S e o F w) (Fin (t*(D.card+1))) :=
    fixed_dictionary inv still (center S e o) rs
  have size : (Fintype.card (Fin (t*(D.card+1))):ℝ) ≤ ((D.card:ℝ)+1) * ((t*a:ℕ):ℝ) := by
    rw [Fintype.card_fin]
    exact entries D ha t
  have fee := rule ur (moving_known r) (fixed_known r) my mx
    (exceptional_events m l V offset) (exceptional_hit μ sub inv still live cover rc rs offset)
    (exceptional_expense m hp dom paid offset) code size le_rfl measureReal_le_one mass
    (chosen_sparse spell chosen live W e o F C) test (root_decode po sub inv still rs)
  exact charge_rate (Nat.mul_pos ht ha) nn hold (restore m l pos dom)
    (final_charge pos.le (probability_le m dom) pe root small mi fee)

end CutOverlaps.History.Junction.Ledger
end

/-! Synchronize the observation subsequence with the eventual
annular and finite-tree estimates. The block size and menu are
fixed before choosing any observation on this subsequence. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module
open Orbit Rotor Cells

universe u
variable {A : Type u} {E : Type*} {K : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [Fintype K]
variable {S : Similarities A E} {p : Law A} {e : E ≃ₗᵢ[ℝ] Space K}
variable {F : Plane K} {W : Submodule ℝ E} {o : E}
variable {n a t N C L : ℕ} {Ω : Type u}

open Layer
variable [Countable A] [MeasurableSingletonClass A] [FiniteDimensional ℝ E] [Nonempty A]

variable [BorelSpace E]
variable {c : WordCode p S N} {M : ℕ} {κ low ζ ε B ξ T : ℝ}
variable {D : Finset (Word A a)} {err : ℕ → ℝ}

theorem frequent_price (data : IntegrableWords p S)
    (spell : FiniteSpelling c) (stable : S.stable p W) (lt : W < (S.carrier p).direction)
    (strict : S.StrictAt p W) (po : o ∈ S.carrier p)
    (sub : ArcTest.chart e W ≤ F) (inv : invariant (Contact.marker S e) F)
    (still : Still (Contact.marker S e) F) (supply : Supply c W e o F)
    (nn : 0 ≤ T) (restore : Recover S p W T err)
    (pz : 0 < ζ) (half : ζ < 1/2) (pe : 0 < ε) :
    ∃ L : ℕ, ∃ᶠ n : ℕ in atTop, Price S p W K o L T ζ ε err n := by
  obtain ⟨ξ,hξ,get⟩ := supply ζ pz half
  obtain ⟨L,B,G,col,pb,chosen,budget⟩ := data.backward c stable lt strict po
    (show (0:ℝ) < 1/8 by norm_num) (zero_lt_one.trans_le (stretch_one K)) hξ
  obtain ⟨C,hc,next⟩ := get B pb
  obtain ⟨κ,M,low,pk,pm,even,many,hr,ready⟩ := next ε pe
  obtain ⟨a,ha,menus_a⟩ := (menus data.paid (Contact.marker S e) pe).exists
  obtain ⟨D,cheap⟩ := menus_a.exists
  obtain ⟨δ,pd,rules⟩ := settle data spell po sub inv still nn restore half pe ha cheap
    hc pk pm even many hr L B ξ
  let d := degree (Fin N ⊕ Option K) (Option K) K C (⌈B⌉₊+1)
  have tests := ready a ha D d L
  have large := (unbounded_product ha).comp unbounded_squares
  have eventual := large.eventually (budget (δ/2) (by positivity))
  refine ⟨L,large.frequently ?_⟩
  refine (tests.and_eventually ((unbounded_squares.eventually rules).and eventual)).mono ?_
  rintro g ⟨sample,rule,V,cover,paid⟩
  exact rule (chosen _) cover paid (sample (G _) (col _) (chosen _))

end CutOverlaps.History.Junction.Ledger
end

/-! The speed of the observable quotient products is bounded by
the natural cost. Both terms are first compared in bits and are
converted back to natural logarithms only at the last step. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module
open Orbit Rotor Cells

universe u
variable {A : Type u} {E : Type*} {K : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [Fintype K]
variable {S : Similarities A E} {p : Law A} {e : E ≃ₗᵢ[ℝ] Space K}
variable {F : Plane K} {W : Submodule ℝ E} {o : E}
variable {n a t N C L : ℕ} {Ω : Type u}

open Layer
variable [Countable A] [MeasurableSingletonClass A] [FiniteDimensional ℝ E] [Nonempty A]

variable [BorelSpace E]
variable {c : WordCode p S N} {M : ℕ} {κ low ζ ε B ξ T : ℝ}
variable {D : Finset (Word A a)} {err : ℕ → ℝ}

theorem price_limit (data : IntegrableWords p S) (stable : S.stable p W)
    (lim : Tendsto err atTop (𝓝 0)) (often : ∃ᶠ n : ℕ in atTop,
      Price S p W K o L T ζ ε err n) :
    S.speed p W / Real.log 2 ≤ Trip.chi p S.ρ * S.D p W / Real.log 2 +
      coefficient K * ε + ζ*T := by
  have cst := (tendsto_const_nhds (x := constant K o L)).div_atTop
    tendsto_natCast_atTop_atTop
  have cost := ((((natural_limit data stable).add_const (coefficient K * ε)).add cst).add_const
    (ζ*T)).add lim
  rw [add_zero,add_zero] at cost
  exact frequent_le (observable_limit data stable) cost often

theorem vanish_errors {x y U T : ℝ}
    (h : ∀ ζ : ℝ, 0 < ζ → ζ < 1/2 → x ≤ y + U*ζ + ζ*T) : x ≤ y := by
  have lim : Tendsto (fun z : ℝ => y + U*z + z*T) (𝓝[>] 0) (𝓝 y) := by
    have l : Tendsto (fun z : ℝ => y + U*z + z*T) (𝓝 0) (𝓝 (y + U*0 + 0*T)) :=
      (tendsto_const_nhds.add (tendsto_id.const_mul U)).add (tendsto_id.mul_const T)
    simpa using l.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with z pz small
  exact h z pz small

theorem speed_le (data : IntegrableWords p S) (c : WordCode p S N)
    (spell : FiniteSpelling c) (stable : S.stable p W) (lt : W < (S.carrier p).direction)
    (strict : S.StrictAt p W) (po : o ∈ S.carrier p)
    (inv : invariant (Contact.marker S e) F) (sub : ArcTest.chart e W ≤ F)
    (still : Still (Contact.marker S e) F) (supply : Supply c W e o F) :
    S.speed p W ≤ Trip.chi p S.ρ * S.D p W := by
  obtain ⟨T,err,nn,lim,restore⟩ := recover_observable data W
  apply (div_le_div_iff_of_pos_right log_two_pos).mp
  apply vanish_errors (U := coefficient K) (T := T)
  intro z pz half
  obtain ⟨L,often⟩ := frequent_price data spell stable lt strict po sub inv still supply
    nn restore pz half pz
  exact price_limit data stable lim often

end CutOverlaps.History.Junction.Ledger
end

/-! Closing the entropy argument for the test space determined by
the rotation kernel. The remaining input is the geometric supply
of observations, rather than any assertion about entropy rates. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module
open Orbit Rotor Cells

universe u
variable {A : Type u} {E : Type*} {K : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [Fintype K]
variable {S : Similarities A E} {p : Law A} {e : E ≃ₗᵢ[ℝ] Space K}
variable {F : Plane K} {W : Submodule ℝ E} {o : E}
variable {n a t N C L : ℕ} {Ω : Type u}

open Layer
variable [Countable A] [MeasurableSingletonClass A] [FiniteDimensional ℝ E] [Nonempty A]

variable [BorelSpace E]
variable {c : WordCode p S N} {M : ℕ} {κ low ζ ε B ξ T : ℝ}
variable {D : Finset (Word A a)} {err : ℕ → ℝ}

theorem speed_eq (data : IntegrableWords p S) (c : WordCode p S N)
    (spell : FiniteSpelling c) (stable : S.stable p W) (lt : W < (S.carrier p).direction)
    (strict : S.StrictAt p W) (po : o ∈ S.carrier p)
    (supply : Supply c W e o (ArcTest.split (Contact.marker S e) (ArcTest.chart e W))) :
    S.speed p W = Trip.chi p S.ρ * S.D p W := by
  have inv := (CompactTurn.carries (Contact.marker S e)).plane (ArcTest.chart_inv e stable)
  exact le_antisymm (speed_le data c spell stable lt strict po inv (Rotor.below _ _)
    (ArcTest.still _ _) supply) (data.entropy_bound stable)

end CutOverlaps.History.Junction.Ledger
end
