import CutOverlaps.SpeedsOperators

/-! Splitting the second motion into equal pieces removes the loss of a local logarithm chart. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge Infinitesimal NormedSpace

variable {K J : Type*} [Fintype K] [Fintype J] {G : Subgroup (Turn K)}
  {ρ : G →* Turn J} {X Z : Endo K} {Y T : Endo J} {r : ℕ → ℝ}

theorem split_chord {n : ℕ} (x : X ∈ Gauge.tangent G)
    (small : ‖X‖ ≤ Real.pi) (y : Y ∈ Gauge.tangent (⊤ : Subgroup (Turn J)))
    (b : ‖Y‖ ≤ n * ‖X‖) :
    dist (exp Y) (1 : Endo J) ≤ n * dist (exp X) (1 : Endo K) := by
  by_cases z : n = 0
  · rw [z,Nat.cast_zero,zero_mul] at b
    have eq := norm_eq_zero.mp (le_antisymm b (norm_nonneg Y))
    rw [eq,exp_zero,dist_self,z,Nat.cast_zero,zero_mul]
  have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero z)
  let Z : Endo J := (n:ℝ)⁻¹ • Y
  have tiny : ‖Z‖ ≤ ‖X‖ := by
    unfold Z
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr pos).le,inv_mul_le_iff₀ pos]
    exact b
  have m : Z ∈ Gauge.tangent (⊤ : Subgroup (Turn J)) :=
    (Gauge.tangent _).smul_mem _ y
  have le : dist (exp Z) 1 ≤ dist (exp X) 1 := by
    rw [arc_formula m (tiny.trans small),arc_formula (monotone (le_top : G ≤ ⊤) x) small]
    exact arc_mono (norm_nonneg _) small tiny
  haveI : CompactSpace (⊤ : Subgroup (Turn J)) :=
    isCompact_iff_compactSpace.mp (by rw [Subgroup.coe_top]; exact isCompact_univ)
  obtain ⟨U,_,e⟩ := exponential_member m
  have power : Rotor.matrix (U ^ n) = exp Y := by
    rw [matrix_power,e]
    change (exp ((n:ℝ)⁻¹ • Y))^n = _
    rw [steps_exp (B:=Endo J) Y ((n:ℝ)⁻¹) n,mul_inv_cancel₀ pos.ne',one_smul]
  have k := step_pow U n
  rw [←power]
  refine k.trans (mul_le_mul_of_nonneg_left ?_ pos.le)
  rwa [←e] at le

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! The differential estimate is uniform even over all source groups with perfect Lie algebra. The bound uses the number of target coordinates minus one. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge Infinitesimal NormedSpace

variable {K J : Type*} [Fintype K] [Fintype J] {G : Subgroup (Turn K)}
  {ρ : G →* Turn J} {X Z : Endo K} {Y T : Endo J} {r : ℕ → ℝ}

theorem derivative_bound [CompactSpace G] (cont : Continuous ρ) (pf : brackets G = Gauge.tangent G)
    (h : (X,Y) ∈ graph ρ) :
    ‖Y‖ ≤ ((Fintype.card J - 1 : ℕ) : ℝ) * ‖X‖ := by
  obtain ⟨F,inj,mul,_,d,diag,_⟩ := diagonalize (second_mem h)
  exact normal_bound (skew_normal (second_mem h)) F inj mul diag (by positivity)
    (frequencies cont pf h F mul diag)

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! Any logarithm in the source Lie algebra has a compatible target logarithm with the uniform dimension bound. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge Infinitesimal NormedSpace

variable {K J : Type*} [Fintype K] [Fintype J] {G : Subgroup (Turn K)}
  {ρ : G →* Turn J} {X Z : Endo K} {Y T : Endo J} {r : ℕ → ℝ}

theorem carry [CompactSpace G] (cont : Continuous ρ) (h : (X,Y) ∈ graph ρ)
    {u : G} (e : exp X = Rotor.matrix u.val) :
    exp Y = Rotor.matrix (ρ u) := by
  obtain ⟨v,hv,b⟩ := flows cont h zero_lt_one
  rw [one_smul,e] at hv
  have eq : v = u := Subtype.ext (Rotor.matrix_injective hv)
  rw [one_smul,eq] at b
  exact b.symm

theorem compatible [CompactSpace G] (pf : brackets G = Gauge.tangent G)
    (cont : Continuous ρ) {u : G} (h : X ∈ Gauge.tangent G) (e : exp X = Rotor.matrix u.val) :
    ∃ Y ∈ Gauge.tangent (⊤ : Subgroup (Turn J)), exp Y = Rotor.matrix (ρ u) ∧
      ‖Y‖ ≤ ((Fintype.card J - 1 : ℕ) : ℝ) * ‖X‖ := by
  obtain ⟨Y,a⟩ := lift cont h
  exact ⟨Y,second_mem a,carry cont a e,derivative_bound cont pf a⟩

def Chart (G : Subgroup (Turn K)) (r : ℝ) : Prop :=
  ∀ u : G, dist u 1 < r →
    ∃ X ∈ Gauge.tangent G, ‖X‖ ≤ Real.pi ∧ exp X = Rotor.matrix u.val

theorem chart (G : Subgroup (Turn K)) [CompactSpace G] : ∃ r > (0:ℝ), Chart G r := by
  obtain ⟨r,p,b⟩ := Metric.eventually_nhds_iff.mp (logarithms G Real.pi_pos)
  refine ⟨r,p,fun u hu => ?_⟩
  obtain ⟨X,h,k,e⟩ := b hu
  exact ⟨X,h,k.le,e⟩

theorem small_step [CompactSpace G] (pf : brackets G = Gauge.tangent G)
    {r : ℝ} (a : Chart G r) (cont : Continuous ρ)
    {u : G} (near : dist u 1 < r) :
    Rotor.step (ρ u) ≤ ((Fintype.card J - 1 : ℕ) : ℝ) * dist u 1 := by
  obtain ⟨X,hx,n,e⟩ := a u near
  obtain ⟨Y,hy,f,k⟩ := compatible pf cont hx e
  have d := split_chord hx n hy k
  rw [e,f] at d
  exact d

theorem local_bound [CompactSpace G] (pf : brackets G = Gauge.tangent G)
    {r : ℝ} (a : Chart G r) (cont : Continuous ρ)
    {x y : G} (near : dist x y < r) :
    dist (ρ x) (ρ y) ≤ ((Fintype.card J - 1 : ℕ) : ℝ) * dist x y := by
  have d : dist (x*y⁻¹) 1 = dist x y := by
    simpa only [mul_inv_cancel] using Rotor.right y.val⁻¹ x.val y.val
  have e : Rotor.step (ρ (x*y⁻¹)) = dist (ρ x) (ρ y) := by
    rw [map_mul,map_inv]
    simpa only [mul_inv_cancel] using Rotor.right (ρ y)⁻¹ (ρ x) (ρ y)
  have h := small_step pf a cont (u:=x*y⁻¹) (d.trans_lt near)
  rwa [d,e] at h

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! The same source chart works for every representation. Outside the chart the diameter takes over, so the dimension coefficient needs no extra factor once the dimension is large. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge Infinitesimal NormedSpace

variable {K J : Type*} [Fintype K] [Fintype J] {G : Subgroup (Turn K)}
  {ρ : G →* Turn J} {X Z : Endo K} {Y T : Endo J} {r : ℕ → ℝ}

theorem diameter (A B : Turn J) : dist A B ≤ 2 := by
  have e : Rotor.step (A*B⁻¹) = dist A B := by
    simpa only [mul_inv_cancel] using Rotor.right B⁻¹ A B
  exact e.symm.le.trans (step_le_two _)

theorem at_scale [CompactSpace G] (pf : brackets G = Gauge.tangent G)
    {r : ℝ} (p : 0 < r) (a : Chart G r) (cont : Continuous ρ) {D : ℝ}
    (hi : ((Fintype.card J - 1 : ℕ) : ℝ) ≤ D) (far : 2 / r ≤ D) (x y : G) :
    dist (ρ x) (ρ y) ≤ D * dist x y := by
  rcases lt_or_ge (dist x y) r with near|large
  · exact (local_bound pf a cont near).trans (mul_le_mul_of_nonneg_right hi dist_nonneg)
  have nn := (div_nonneg (by norm_num : (0:ℝ) ≤ 2) p.le).trans far
  exact (diameter _ _).trans (((div_le_iff₀ p).mp far).trans (mul_le_mul_of_nonneg_left large nn))

theorem envelope [CompactSpace G] (pf : brackets G = Gauge.tangent G) :
    ∃ A > (0:ℝ), ∀ j : ℕ, ∀ ρ : G →* Turn (Fin j), Continuous ρ →
      ∀ x y : G, dist (ρ x) (ρ y) ≤ max A ((j - 1 : ℕ) : ℝ) * dist x y := by
  obtain ⟨r,p,a⟩ := chart G
  refine ⟨2/r,by positivity,?_⟩
  intro j ρ cont x y
  exact at_scale pf p a cont (by rw [Fintype.card_fin]; exact le_max_right _ _) (le_max_left _ _) x y

theorem eventually_exact [CompactSpace G] (pf : brackets G = Gauge.tangent G) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ ρ : G →* Turn (Fin j), Continuous ρ →
      ∀ x y : G, dist (ρ x) (ρ y) ≤ ((j - 1 : ℕ) : ℝ) * dist x y := by
  obtain ⟨A,_,e⟩ := envelope pf
  obtain ⟨N,n⟩ := exists_nat_gt A
  refine ⟨N+1,?_⟩
  intro j h ρ cont x y
  have l : A ≤ ((j - 1 : ℕ) : ℝ) := n.le.trans (Nat.cast_le.mpr (by omega))
  simpa only [max_eq_right l] using e j ρ cont x y

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! A connected source allows the exact zero coefficient in dimensions zero and one. In all sufficiently large dimensions the factor is j minus one, without a source-dependent multiplier. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace LinearSpeed
open Orbit Rotor Speed CompactTurn Gauge Infinitesimal NormedSpace

variable {K J : Type*} [Fintype K] [Fintype J] {G : Subgroup (Turn K)}
  {ρ : G →* Turn J} {X Z : Endo K} {Y T : Endo J} {r : ℕ → ℝ}

theorem small_target [CompactSpace G] [PreconnectedSpace G]
    (pf : brackets G = Gauge.tangent G) (cont : Continuous ρ)
    (low : Fintype.card J ≤ 1) (x y : G) : ρ x = ρ y := by
  obtain ⟨r,p,a⟩ := chart G
  have c : IsLocallyConstant ρ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u
    filter_upwards [Metric.ball_mem_nhds u p] with v hv
    have k := local_bound pf a cont (Metric.mem_ball.mp hv)
    rw [Nat.sub_eq_zero_of_le low,Nat.cast_zero,zero_mul] at k
    exact dist_le_zero.mp k
  exact c.apply_eq_of_preconnectedSpace x y

theorem linear [CompactSpace G] [PreconnectedSpace G] (pf : brackets G = Gauge.tangent G) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j : ℕ, ∀ ρ : G →* Turn (Fin j), Continuous ρ →
      ∀ x y : G, dist (ρ x) (ρ y) ≤ C * ((j - 1 : ℕ) : ℝ) * dist x y := by
  obtain ⟨A,_,e⟩ := envelope pf
  let C := max A 1
  have pc : 1 ≤ C := le_max_right _ _
  refine ⟨C,pc,?_⟩
  intro j ρ cont x y
  rcases le_or_gt j 1 with low|high
  · have c := small_target pf cont (by rwa [Fintype.card_fin]) x y
    rw [c,dist_self,Nat.sub_eq_zero_of_le low,Nat.cast_zero,mul_zero,zero_mul]
  have p : 1 ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j-1)
  refine (e j ρ cont x y).trans (mul_le_mul_of_nonneg_right (max_le ?_ ?_) dist_nonneg)
  · exact (le_max_left A 1).trans (le_mul_of_one_le_right (zero_le_one.trans pc) p)
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) pc

theorem lipschitz [CompactSpace G] [PreconnectedSpace G]
    (discrete : ∃ ε : ℝ, 0 < ε ∧ ∀ U ∈ G, Center.central G U → dist U 1 < ε → U = 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j : ℕ, ∀ ρ : G →* Turn (Fin j), Continuous ρ →
      ∀ x y : G, dist (ρ x) (ρ y) ≤ C * ((j - 1 : ℕ) : ℝ) * dist x y := by
  have conn : IsPreconnected (G : Set (Turn K)) :=
    isPreconnected_iff_preconnectedSpace.mpr inferInstance
  exact linear (Infinitesimal.perfect conn discrete)

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end
