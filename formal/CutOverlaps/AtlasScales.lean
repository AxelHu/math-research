import CutOverlaps.AtlasTranslation
import CutOverlaps.PlaceSelectRiserFinal
import CutOverlaps.PlaceSelectWatchFinal

/-! Returning to the true component precision and the shared uniform translation, for all real layers. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled
open DistinctPressure

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {q : Pack A} {b : A} {s h N : ℕ}

variable [Fintype A] (q : Pack A) (p : Normal F K D I V i r)

open Shield CollisionSum
variable {X : Type*} [Fintype X] {M : ℕ}
    (a : Target φ I M n X) {μ : X → ℝ}
    {ε ζ B h : ℝ}

theorem budget_precisions (large : 11 ≤ h) :
    4 ≤ ⌊Scale.resolution (h/2)⌋₊ ∧
      2 * ⌊Scale.resolution (h/2)⌋₊ + 1 ≤ depth (3*⌊h⌋₊/4) := by
  have low : 4 ≤ Scale.resolution (h/2) := by
    refine le_trans ?_ (Scale.resolution_mono (by linarith : (2:ℝ) ≤ h/2))
    norm_num [Scale.resolution]
  have cap : h/2+2 ≤ 3*(⌊h⌋₊:ℝ)/4 := by
    linarith only [large,Nat.lt_floor_add_one h]
  have eq : Scale.resolution (h/2+2) = Scale.resolution (h/2)*4 := by
    norm_num [Scale.resolution,Real.rpow_add (by norm_num : 0 < (2:ℝ))]
  refine ⟨Nat.le_floor (by simpa using low),?_⟩
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine le_trans ?_ ((Scale.resolution_mono cap).trans (depth_ge _))
  rw [eq]
  push_cast
  have bound := Nat.floor_le ((by norm_num : (0:ℝ) ≤ 4).trans low)
  linarith only [low,bound]

omit [Fintype A] in
theorem original_scale (pos : ∀ x, 0 < μ x) (large : 0 ≤ h) :
    conditional μ (a.part (Scale.resolution (2*h))) id ≤
      conditional μ (a.tag (depth (2*⌊h⌋₊))) id := by
  have floor : ((depth (2*⌊h⌋₊)):ℝ) ≤ Scale.resolution (2*h) := by
    refine le_trans ?_ (Scale.resolution_mono
      (mul_le_mul_of_nonneg_left (Nat.floor_le large) (by norm_num : (0:ℝ) ≤ 2)))
    rw [show 2*(⌊h⌋₊:ℝ) = ((2*⌊h⌋₊:ℕ):ℝ) by push_cast; rfl,
      depth,Nat.ceil_natCast,Scale.resolution,Real.rpow_natCast,Nat.cast_pow,Nat.cast_ofNat]
  rw [conditional_of_refinement μ (a.part (Scale.resolution (2*h))) id (fun _ _ h => congrArg (a.part _) h),
    conditional_of_refinement μ (a.tag (depth (2*⌊h⌋₊))) id (fun _ _ h => congrArg (a.tag _) h)]
  refine sub_le_sub_left (CollisionSum.entropy_mono pos ?_) _
  intro x y eq
  change a.part (depth (2*⌊h⌋₊)) y = a.part (depth (2*⌊h⌋₊)) x
  rw [a.coarsen floor y,a.coarsen floor x,eq]

def tailCost (ε C : ℝ) (n : ℕ) :=
  (1+2*ε) * (2 / (⌊Scale.resolution ((n:ℝ)/2)⌋₊:ℝ) * nine) +
    8*(C+5*nine)/(3*(n:ℝ)^2) + ((4:ℝ)^n)⁻¹

theorem tail_uniform {j : ℕ} {b : ℝ} (live : 1 ≤ M) (hn : 11 ≤ n)
    (pos : ∀ x, 0 < μ x) (eps : 0 < ε) (nn : 0 ≤ B)
    (margins : Scale.Margins ε j b ζ)
    (step : Scale.Step (q.track p) (a.score μ) a.classes n ε ζ (2*(B+5*nine)) (slack M n))
    (h : ℝ) (large : n ≤ h) :
    conditional μ (a.part (Scale.resolution (2*h))) id ≤
      (1+2*ε) * (q.limit p - profile q p (Scale.resolution (h/2))) + tailCost ε B n := by
  have nlarge : (11:ℝ) ≤ n := by exact_mod_cast hn
  have hlarge := nlarge.trans large
  have low : n ≤ ⌊h⌋₊ := Nat.le_floor large
  have raw := (original_scale a pos ((by norm_num : (0:ℝ) ≤ 11).trans hlarge)).trans
    (sharpen q p a live (by omega) pos eps nn margins step ⌊h⌋₊ (Nat.cast_le.mpr low))
  obtain ⟨pl,cap⟩ := budget_precisions hlarge
  have test := profile_compare q p pl cap
  have relax : (2:ℝ)/(⌊Scale.resolution (h/2)⌋₊:ℝ) ≤
      2/(⌊Scale.resolution ((n:ℝ)/2)⌋₊:ℝ) := by
    refine div_le_div_of_nonneg_left (by norm_num) ?_ ?_
    · exact Nat.cast_pos.mpr ((by norm_num : 0 < 4).trans_le (budget_precisions nlarge).1)
    exact Nat.cast_le.mpr (Nat.floor_mono (Scale.resolution_mono
      (div_le_div_of_nonneg_right large (by norm_num))))
  have gap := test.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right relax nine_nonneg))
  have charge : 8*(B+5*nine)/(3*(⌊h⌋₊:ℝ)^2) ≤ 8*(B+5*nine)/(3*(n:ℝ)^2) := by
    have pn : (0:ℝ) < n := by linarith only [nlarge]
    exact div_le_div_of_nonneg_left (by have := nine_nonneg; positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pn.le (Nat.cast_le.mpr low) _) (by norm_num))
  unfold tailCost
  change _ ≤ q.track p (3*⌊h⌋₊/4) + _ at gap
  linarith only [raw,charge,mul_le_mul_of_nonneg_left gap
    (by positivity : 0 ≤ 1+2*ε)]

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! Mutual information including the revealed uniform translation has the actual point-information limit. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled
open DistinctPressure

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {q : Pack A} {b : A} {s h N : ℕ}

variable [Fintype A] (q : Pack A) (p : Normal F K D I V i r)

theorem profile_le (v : ℝ) : profile q p v ≤ q.limit p := by
  have z := integral_mono (info_integrable q p ⌊v⌋₊) (integrable_const (q.limit p))
    (fun o => info_upper q p _ o)
  simpa only [profile,integral_const,probReal_univ,one_smul] using z

theorem profile_limit : Tendsto (profile q p) atTop (𝓝 (q.limit p)) := by
  refine tendsto_order.mpr ⟨fun c below => ?_,fun c above =>
    Eventually.of_forall (fun v => (profile_le q p v).trans_lt above)⟩
  have pos := half_pos (sub_pos.mpr below)
  filter_upwards [tendsto_nat_floor_atTop.eventually (info_lower q p pos)] with v bound
  have z := integral_mono (integrable_const (q.limit p - (q.limit p-c)/2))
    (info_integrable q p ⌊v⌋₊) bound
  rw [integral_const,probReal_univ,one_smul] at z
  exact lt_of_lt_of_le (by linarith only [below]) z

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! Uniform error going to zero, independently of the packet, component partition and layer. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled
open DistinctPressure

theorem tailCost_zero (ε C : ℝ) : Tendsto (tailCost ε C) atTop (𝓝 0) := by
  have rise := tendsto_natCast_atTop_atTop (R:=ℝ)
  have half : Tendsto (fun n : ℕ => (n:ℝ)/2) atTop atTop :=
    rise.atTop_div_const (by norm_num)
  have grows := rise.comp (tendsto_nat_floor_atTop.comp (Scale.resolution_top.comp half))
  have left : Tendsto (fun n : ℕ => 2 / (⌊Scale.resolution ((n:ℝ)/2)⌋₊:ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop grows
  have middle : Tendsto (fun n : ℕ => 8*(C+5*nine)/(3*(n:ℝ)^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (((tendsto_pow_atTop (n:=2) (by decide)).comp rise).const_mul_atTop (by norm_num))
  have right : Tendsto (fun n : ℕ => ((4:ℝ)^n)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (4:ℝ))).inv_tendsto_atTop
  simpa only [tailCost,zero_mul,mul_zero,zero_add] using
    (((left.mul_const nine).const_mul (1+2*ε)).add middle).add right

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {q : Pack A} {b : A} {s h N : ℕ}

variable [Fintype A] (q : Pack A) (p : Normal F K D I V i r)

open Shield CollisionSum
variable {X : Type*} [Fintype X] {M : ℕ}
    (a : Target φ I M n X) {μ : X → ℝ}
    {ε ζ B h : ℝ}

theorem at_layout {j L : ℕ} {b : ℝ} {W : Plan φ I M}
    (s : Layout W a q μ l L)
    (live : 1 ≤ M) (hn : 11 ≤ n)
    (pos : ∀ x, 0 < μ x) (total : ∑ x, μ x = 1)
    (eps : 0 < ε) (small : ε < 1/2) (nn : 0 ≤ B) (margins : Scale.Margins ε j b ζ)
    (ok : Ready p W L n ζ) (test : s.Detects p ε ζ B) (h : ℝ) (large : n ≤ h) :
    conditional μ (a.part (Scale.resolution (2*h))) id ≤
      (1+2*ε) * (q.limit p - profile q p (Scale.resolution (h/2))) + tailCost ε B n := by
  have hz := margins.2.2.2.2
  exact tail_uniform q p a live hn pos eps nn margins
    (s.step p live pos total eps small hz.1 hz.2.1 nn ok test) h large

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! The tail estimate at the original real resolution for arbitrary long packets. Thresholds for contraction precede slot layout and all finer choices. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled
open DistinctPressure

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {q : Pack A} {b : A} {s h N : ℕ}

open Shield CollisionSum
variable [Fintype A] {ε θ α : ℝ} {M : ℕ} (d : Disks.Ground F K D I V i r)

/-- For a fixed packet-loss tolerance, the contraction threshold is uniform
in the length and precision of the finer tests. The error is independent of
the layer and of the entire packet law. -/
theorem applied (live : 1 ≤ M) (pos : 0 < ε) (small : ε < 1/2)
    (pa : 0 < α) (G : ℕ) (cap : Lens.Precision D (ε/10) θ) :
    ∀ᶠ B : ℕ in atTop, ∀ L E R H₀ F₀ : ℕ, ∀ W : Plan φ I M,
      ∀ᶠ n : ℕ in atTop, ∀ {X : Type*} [Fintype X] [Nonempty X] {μ : X → ℝ}
        {a : Target φ I M n X} {q : Pack A} {l : ℕ},
        Layout W a q μ l L → (∀ x, 0 < μ x) → (∑ x, μ x) = 1 →
        q.Contracts φ I (B*n) → q.Spread d.base n α E →
        (∀ N : ℕ, H₀*n ≤ N → Lens.Lists (q.seedLaw d.base) (Subtype.val : K → ℂ) N θ cap.β) →
        q.Macro φ I K D (B*n) F₀ G R cap.η →
        ∀ h : ℝ, n ≤ h →
          conditional μ (a.part (Scale.resolution (2*h))) id ≤
            (1+2*ε) * (q.limit d.base - profile q d.base (Scale.resolution (h/2))) +
              tailCost ε 6 n := by
  filter_upwards [Watch.detects d cap live pos small pa G] with B tests
  intro L E R H₀ F₀ W
  obtain ⟨j,b,ζ,margins⟩ := Scale.exists_margins pos
  have hz := margins.2.2.2.2
  filter_upwards [eventually_ge_atTop 11,ready d.base W L hz.1 hz.2.1,
    tests L E R H₀ F₀ ζ hz.1 hz.2.1] with n hn ok detect
  intro X fin ne μ a q l s positive total cost spread lists gates
  exact at_layout q d.base a s live hn positive total pos small (by norm_num : (0:ℝ) ≤ 6)
    margins ok (detect s cost spread lists gates)

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! The tail estimate on the packet laws constructed for the descent, from the normalized configuration alone. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled
open DistinctPressure

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {q : Pack A} {b : A} {s h N : ℕ}

open Shield CollisionSum
variable [Fintype A] {ε : ℝ} (p : Normal F K D I V i r)

/-- For the packets used in the descent, choose the entire family, the
margin and the vanishing uniform error. The input contains no test,
component-entropy or resolution assumption. -/
theorem constructed (pos : 0 < ε) (small : ε < 1/2) :
    ∃ W : Plan φ I (Fintype.card A), ∀ (Q : Slotted W.S) (J : ℕ), 0 < J →
      ∃ (L : ℕ) (c ζ C : ℝ), 0 < ζ ∧ ζ < 1/20 ∧
        Tendsto (tailCost ε C) atTop (𝓝 0) ∧ ∀ τ : ℝ, 0 < τ → ∀ N : ℕ,
          ∃ n ≥ N, ∃ z : Shield.Stage p W Q L n J c ε ζ C, z.error ≤ τ*n ∧
            Tendsto (profile z.q p) atTop (𝓝 (z.q.limit p)) ∧
            ∀ h : ℝ, n ≤ h →
              conditional (p.mass n) (z.target.part (Scale.resolution (2*h))) id ≤
                (1+2*ε) * (z.q.limit p - profile z.q p (Scale.resolution (h/2))) +
                  tailCost ε C n := by
  letI : Nonempty A := ⟨i⟩
  obtain ⟨d⟩ := Disks.ground p
  obtain ⟨W⟩ := Shield.plan p (Fintype.card A)
  obtain ⟨j,b,ζ,margins⟩ := Scale.exists_margins pos
  have hz := margins.2.2.2.2
  refine ⟨W,?_⟩
  intro Q J hj
  obtain ⟨L,C,nn,build⟩ := Riser.supply d W ε pos small Q J hj ζ hz.1 hz.2.1
  refine ⟨L,2*d.P,ζ,C,hz.1,hz.2.1,tailCost_zero ε C,?_⟩
  intro τ pt N
  obtain ⟨k,after⟩ := eventually_atTop.1 (ready p W L hz.1 hz.2.1)
  obtain ⟨n,hn,z,fee⟩ := build τ pt (max N (max 11 k))
  refine ⟨n,by omega,z,fee,profile_limit z.q p,?_⟩
  exact at_layout z.q p z.target z.draw Fintype.card_pos (by omega) p.mass_pos
    (p.mass_total n) pos small nn margins (after n (by omega)) z.observed

end Sampled
end CutOverlaps.History.Sets.Scan
end
