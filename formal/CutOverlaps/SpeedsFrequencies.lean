import CutOverlaps.SpeedsGraph

/-! Growing a set of frequencies one index at a time gives a triangular bound on the sum of distances, including repeated eigenvalues. -/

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

variable {ι : Type*} (d : ι → ℂ) (R : ℝ) (i : ι)

def CloseSet (S : Finset ι) : Prop :=
  i ∈ S ∧ (∀ k ∈ S, dist (d i) (d k) ≤ ((S.card:ℝ) - 1) * (2 * R)) ∧
    ∑ k ∈ S, dist (d i) (d k) ≤ (S.card:ℝ) * ((S.card:ℝ) - 1) * R

theorem seed : CloseSet d R i {i} := by simp [CloseSet]

theorem grow (nn : 0 ≤ R) {S : Finset ι} (h : CloseSet d R i S)
    {j k : ι} (inS : j ∈ S) (outS : k ∉ S) (near : dist (d j) (d k) ≤ 2 * R) :
    CloseSet d R i (insert k S) := by
  have step : dist (d i) (d k) ≤ S.card * (2 * R) := by
    refine (dist_triangle _ (d j) _).trans ((add_le_add (h.2.1 j inS) near).trans_eq ?_)
    ring
  refine ⟨Finset.mem_insert_of_mem h.1,?_,?_⟩
  · intro l hl
    rw [Finset.card_insert_of_notMem outS,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    rcases Finset.mem_insert.mp hl with rfl | m
    · exact step
    exact (h.2.1 l m).trans (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity))
  · rw [Finset.sum_insert outS,Finset.card_insert_of_notMem outS,Nat.cast_add,Nat.cast_one]
    exact (add_le_add step h.2.2).trans_eq (by ring)

theorem cluster [Fintype ι] (nn : 0 ≤ R) :
    ∃ S : Finset ι, CloseSet d R i S ∧ ∀ j ∈ S, ∀ k ∉ S, 2 * R < dist (d j) (d k) := by
  let U := Finset.univ.filter (CloseSet d R i)
  have nonempty : U.Nonempty := ⟨{i},Finset.mem_filter.mpr ⟨Finset.mem_univ _,seed _ _ _⟩⟩
  obtain ⟨S,a,b⟩ := U.exists_max_image Finset.card nonempty
  have c := (Finset.mem_filter.mp a).2
  refine ⟨S,c,fun j m k n => lt_of_not_ge fun near => ?_⟩
  have e := b (insert k S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,grow d R i nn c m n near⟩)
  rw [Finset.card_insert_of_notMem n] at e
  exact Nat.not_succ_le_self _ e

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! Centering a gap-separated cluster gives the factor cardinality minus one, with the empty-index convention supplied by natural subtraction. -/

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

variable {ι : Type*} [Fintype ι]

theorem centered (d : ι → ℂ) {R : ℝ} (nn : 0 ≤ R)
    (trace : ∀ S : Finset ι, (∀ j ∈ S, ∀ k ∉ S, 2 * R < dist (d j) (d k)) →
      ∑ j ∈ S, d j = 0) (i : ι) :
    ‖d i‖ ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * R := by
  obtain ⟨S,h,gap⟩ := cluster d R i nn
  have p := Finset.card_pos.mpr (show S.Nonempty from ⟨i,h.1⟩)
  have bound : ((S.card:ℝ)) * ‖d i‖ ≤ S.card * ((S.card:ℝ)-1) * R := by
    have b := norm_sum_le S (fun k => d i - d k)
    rw [Finset.sum_sub_distrib,trace S gap,sub_zero,Finset.sum_const,
      ←Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at b
    simp only [←dist_eq_norm] at b
    exact b.trans h.2.2
  rw [mul_assoc] at bound
  have p' : 0 < (S.card:ℝ) := by exact_mod_cast p
  have u : S.card ≤ Fintype.card ι := Finset.card_le_univ S
  have v : 1 ≤ Fintype.card ι := p.trans_le u
  rw [Nat.cast_sub v,Nat.cast_one]
  exact (le_of_mul_le_mul_left bound p').trans
    (mul_le_mul_of_nonneg_right (sub_le_sub (Nat.cast_le.mpr u) le_rfl) nn)

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! An eigenfunctional whose eigenvalue is larger than an operator bound must vanish. -/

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

theorem annihilate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E →ₗ[ℝ] ℂ) {d : ℂ} {R : ℝ} (nn : 0 ≤ R) (large : R < ‖d‖)
    (h : ∀ x, ∃ y, ‖y‖ ≤ R * ‖x‖ ∧ f y = d * f x) (x : E) :
    f x = 0 := by
  let F := LinearMap.toContinuousLinearMap f
  have p := nn.trans_lt large
  have b : ‖F‖ ≤ ‖F‖ * R / ‖d‖ := by
    apply F.opNorm_le_bound (by positivity)
    intro z
    obtain ⟨w,b,e⟩ := h z
    have k := (F.le_opNorm w).trans (mul_le_mul_of_nonneg_left b (norm_nonneg F))
    change ‖f w‖ ≤ _ at k
    rw [e,norm_mul] at k
    rw [div_mul_eq_mul_div,le_div_iff₀ p,mul_comm _ ‖d‖,mul_assoc ‖F‖]
    exact k
  have z : F = 0 := by
    apply norm_eq_zero.mp
    exact le_antisymm (le_of_not_gt fun a =>
      (mul_lt_mul_of_pos_left large a).not_ge ((le_div_iff₀ p).mp b)) (norm_nonneg _)
  exact DFunLike.congr_fun z x

theorem bracket_bound (X Z : Endo K) : ‖X*Z-Z*X‖ ≤ 2 * ‖X‖ * ‖Z‖ := by
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq ?_)
  ring

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! A spectral gap on the target makes a matrix coefficient vanish on the entire lifted Lie algebra. -/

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

theorem off_block [CompactSpace G] (cont : Continuous ρ) (h : (X,Y) ∈ graph ρ)
    (k : (Z,T) ∈ graph ρ) (ψ : Endo J →ₗ[ℝ] ℂ) {d : ℂ}
    (eig : ∀ A, ψ (Y * A - A * Y) = d * ψ A) (gap : 2 * ‖X‖ < ‖d‖) :
    ψ T = 0 := by
  obtain ⟨L,b⟩ := extension cont
  let f := ψ.comp (L.comp (Gauge.tangent G).subtype)
  have act : ∀ x : Gauge.tangent G, ∃ y : Gauge.tangent G,
      ‖y‖ ≤ 2 * ‖X‖ * ‖x‖ ∧ f y = d * f x := by
    intro x
    obtain ⟨A,a⟩ := lift cont x.property
    have m := Infinitesimal.bracket_mem (first_mem h) x.property
    refine ⟨⟨_,m⟩,bracket_bound _ _,?_⟩
    change ψ (L (X * x.val - x.val * X)) = d * ψ (L x.val)
    rw [b _ _ (bracket h a),b _ _ a,eig]
  have p := annihilate (E:= ↥(Gauge.tangent G)) f (by positivity) gap act ⟨Z,first_mem k⟩
  change ψ (L Z) = 0 at p
  rwa [b _ _ k] at p

theorem vanish [CompactSpace G] (cont : Continuous ρ) (pf : brackets G = Gauge.tangent G)
    (h : (X,Y) ∈ graph ρ) (φ : Endo J →ₗ[ℝ] ℂ)
    (z : ∀ {x y a b}, (x,a) ∈ graph ρ → (y,b) ∈ graph ρ → φ (a*b-b*a) = 0) :
    φ Y = 0 := by
  obtain ⟨L,c⟩ := extension cont
  have sub : Infinitesimal.brackets G ≤ LinearMap.ker (φ.comp L) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    obtain ⟨a,ha⟩ := lift cont hx
    obtain ⟨b,hb⟩ := lift cont hy
    change φ (L (x*y-y*x)) = 0
    rw [c _ _ (bracket ha hb)]
    exact z ha hb
  rw [pf] at sub
  have p : φ (L X) = 0 := sub (first_mem h)
  rwa [c _ _ h] at p

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! The trace over a block vanishes on commutators if neither factor has entries leaving that block. -/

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

def partialTrace (S : Finset J) : Matrix J J ℂ →ₗ[ℝ] ℂ :=
  ∑ i ∈ S, Matrix.entryLinearMap ℝ ℂ i i

omit [Fintype J] in
theorem trace_apply (S : Finset J) (M : Matrix J J ℂ) :
    partialTrace S M = ∑ i ∈ S, M i i := by
  simp only [partialTrace,LinearMap.sum_apply,Matrix.entryLinearMap_apply]

theorem trace_zero (S : Finset J) (A B : Matrix J J ℂ)
    (a : ∀ i ∈ S, ∀ j ∉ S, A i j = 0) (b : ∀ i ∈ S, ∀ j ∉ S, B i j = 0) :
    partialTrace S (A * B - B * A) = 0 := by
  have prod (M N : Matrix J J ℂ) (m : ∀ i ∈ S, ∀ j ∉ S, M i j = 0) :
      partialTrace S (M * N) = ∑ i ∈ S, ∑ j ∈ S, M i j * N j i := by
    rw [trace_apply]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Matrix.mul_apply]
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro j _ hj
    rw [m i hi j hj,zero_mul]
  rw [map_sub,prod A B a,prod B A b,sub_eq_zero,Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem entry_action (F : Endo J →ₗ[ℝ] Matrix J J ℂ)
    (mul : ∀ A B, F (A * B) = F A * F B) {d : J → ℂ} (diag : F Y = Matrix.diagonal d)
    (i j : J) (T : Endo J) :
    F (Y * T - T * Y) i j = (d i - d j) * F T i j := by
  rw [map_sub,mul,mul,diag,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  ring

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end

/-! In a perfect source algebra every separated group of target frequencies has zero sum. -/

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

theorem frequencies [CompactSpace G] (cont : Continuous ρ) (pf : brackets G = Gauge.tangent G)
    (h : (X,Y) ∈ graph ρ) (F : Endo J →ₗ[ℝ] Matrix J J ℂ)
    (mul : ∀ A B, F (A * B) = F A * F B) {d : J → ℂ} (diag : F Y = Matrix.diagonal d)
    (i : J) : ‖d i‖ ≤ ((Fintype.card J - 1 : ℕ) : ℝ) * ‖X‖ := by
  refine centered d (norm_nonneg X) (fun S sep => ?_) i
  have block {Z : Endo K} {T : Endo J} (k : (Z,T) ∈ graph ρ) :
      ∀ j ∈ S, ∀ l ∉ S, F T j l = 0 := by
    intro j hj l hl
    have g := sep j hj l hl
    rw [dist_eq_norm] at g
    let ψ := (Matrix.entryLinearMap ℝ ℂ j l).comp F
    exact off_block cont h k ψ (entry_action F mul diag j l) g
  have e : partialTrace S (F Y) = 0 := by
    apply vanish cont pf h ((partialTrace S).comp F)
    intro a b c f ac bf
    change partialTrace S (F (c*f-f*c)) = 0
    rw [map_sub,mul,mul]
    exact trace_zero S _ _ (block ac) (block bf)
  simpa only [diag,trace_apply,Matrix.diagonal_apply_eq] using e

end LinearSpeed
end CutOverlaps.Dictionary.MetricCode
end
