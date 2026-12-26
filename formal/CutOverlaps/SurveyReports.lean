import CutOverlaps.SurveyPerturbation

/-! Polynomial coordinates for vector-valued quadratic forms, tested against any scalar reading. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Survey
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Type*} {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f}
    {G F : Lift E} {v x y : E} {K : Set E} {h b i j k l n : ℕ}
variable {U I : Set E} {C r : ℝ}

open MvPolynomial

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]

theorem quadratic (a : Module.Basis ι ℝ V) (L : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    ∃ P : MvPolynomial ι ℝ, ∀ v : V, eval (a.equivFun v) P = L v v := by
  refine ⟨∑ i, ∑ j, X i * X j * MvPolynomial.C (L (a i) (a j)),fun v => ?_⟩
  simp only [map_sum,map_mul,eval_X,eval_C]
  have eq := a.sum_repr v
  conv_rhs => rw [←eq]
  rw [map_sum L,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul L,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc]
  rfl
end Survey
end CutOverlaps.Lorentz
end

/-! The common kernel of the quadratic restrictions on the attractor is already the kernel on the full finite chart. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Survey
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Type*} {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f}
    {G F : Lift E} {v x y : E} {K : Set E} {h b i j k l n : ℕ}
variable {U I : Set E} {C r : ℝ}

open MvPolynomial
variable [FiniteDimensional ℝ E] {d : Coordinates K} {s : Form E}

theorem on_chart (z : QuadricDense d) (span : hull K = ⊤)
    (L : Space E →ₗ[ℝ] Space E →ₗ[ℝ] ℝ)
    (zero : ∀ x ∈ K, L (ray (some x)) (ray (some x)) = 0) (y : E) :
    L (ray (some y)) (ray (some y)) = 0 := by
  let e := Module.finBasis ℝ (Space E)
  obtain ⟨P,ev⟩ := quadratic e L
  let b := (LinearMap.fst ℝ ℝ ℝ).comp ((LinearMap.snd ℝ E (ℝ × ℝ)).comp (hull K).subtype)
  let f := fun i => (e.coord i).comp (hull K).subtype
  have eq (v : hull K) (bv : b v = 1) :
      eval (fun i => f i v / b v) P = L v.val v.val := by
    have a : (fun i => f i v / b v) = e.equivFun v.val := by
      funext i
      rw [bv,div_one]
      rfl
    rw [a,ev]
  let v : hull K := ⟨ray (some y),by rw [span]; exact Submodule.mem_top⟩
  have m : restrictedForm K v v = 0 := null _
  rw [←show eval (fun i => f i v / b v) P = _ from eq v rfl]
  exact z.real_ratio P f b (fun _ => one_ne_zero)
    (fun x => (eq _ rfl).trans (zero _ x.property)) m one_ne_zero

theorem extend (z : QuadricDense d) (span : hull K = ⊤)
    (zero : sectionMap K s = 0) (y : E) :
    s (ray (some y)) (ray (some y)) = 0 := by
  let v := s (ray (some y)) (ray (some y))
  let L : Space E →ₗ[ℝ] Space E →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b => ⟪v,s a b⟫)
      (by intros; simp [inner_add_right]) (by intros; simp [real_inner_smul_right])
      (by intros; simp [inner_add_right]) (by intros; simp [real_inner_smul_right])
  have h : ∀ x ∈ K, L (ray (some x)) (ray (some x)) = 0 := by
    intro x hx
    change ⟪v,sectionMap K s ⟨x,hx⟩⟫ = 0
    rw [zero]
    exact inner_zero_right _
  have e : ⟪v,v⟫ = 0 := on_chart z span L h y
  exact inner_self_eq_zero.mp e
end Survey
end CutOverlaps.Lorentz
end

/-! The section norm on any fixed compact set is controlled by the section norm on the attractor. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Survey
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Type*} {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f}
    {G F : Lift E} {v x y : E} {K : Set E} {h b i j k l n : ℕ}
variable {U I : Set E} {C r : ℝ}

open MvPolynomial
variable [FiniteDimensional ℝ E] {d : Coordinates K} {s : Form E}

theorem section_bound (z : QuadricDense d) (span : hull K = ⊤) (I : Set E)
    [CompactSpace K] [CompactSpace I] :
    ∃ B : ℝ, 0 < B ∧ ∀ s : Form E, ‖sectionMap I s‖ ≤ B * ‖sectionMap K s‖ := by
  obtain ⟨L,eq⟩ := section_lift K
  obtain ⟨B,hb,bd⟩ := controlled ((sectionMap I).comp L)
  refine ⟨B,hb,fun s => ?_⟩
  let u := (sectionMap K).rangeRestrict s
  have h : sectionMap K (s-L u) = 0 := by rw [map_sub,eq]; exact sub_self _
  have same : sectionMap I s = sectionMap I (L u) := by
    rw [←sub_eq_zero,←map_sub]
    exact ContinuousMap.ext fun x => extend z span h x.val
  rw [same]
  exact bd u
end Survey
end CutOverlaps.Lorentz
end

/-! Uniform transfer of the actual discrepancy from the attractor to a compact window. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Survey
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Type*} {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f}
    {G F : Lift E} {v x y : E} {K : Set E} {h b i j k l n : ℕ}
variable {U I : Set E} {C r : ℝ}

open MvPolynomial
variable [FiniteDimensional ℝ E] {d : Coordinates K} {s : Form E}

def expands (K I U : Set E) (B : ℝ) :=
  ∀ F G : Lift E, F.forward U → G.forward U → ∀ r, bounded K F G r → bounded I F G (B*r)

theorem expand (z : QuadricDense d) (span : hull K = ⊤) (live : K.Nonempty)
    (sub : K ⊆ I) (c : Collar I U) (kc : IsCompact K) (ic : IsCompact I) :
    ∃ B : ℝ, 1 ≤ B ∧ expands K I U B := by
  letI := isCompact_iff_compactSpace.mp kc
  letI := isCompact_iff_compactSpace.mp ic
  obtain ⟨B,pb,limit⟩ := section_bound z span I
  refine ⟨max 1 (B*c.distortion^2),le_max_left _ _,?_⟩
  intro F G a b r small x hx
  obtain ⟨v,hv⟩ := live
  have nn := (norm_nonneg _).trans (small.norm hv)
  have p := denom_pos F G x
  have h : ‖sectionMap K (cross F G)‖ ≤ c.distortion^2 * denominator F G x * r := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro y
    rw [cross_value c sub a b,norm_smul,Real.norm_of_nonneg (denom_pos _ _ _).le]
    exact mul_le_mul (denom_le c a b (sub y.property) hx) (small.norm y.property)
      (norm_nonneg _) (by positivity)
  have one := (sectionMap I (cross F G)).norm_coe_le_norm (⟨x,hx⟩ : ↥I)
  rw [cross_value c (Subset.refl _) a b,norm_smul,Real.norm_of_nonneg p.le] at one
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) nn)
  rw [dist_eq_norm]
  apply le_of_mul_le_mul_left _ p
  exact (one.trans ((limit _).trans (mul_le_mul_of_nonneg_left h pb.le))).trans_eq
    (by ring)
end Survey
end CutOverlaps.Lorentz
end

/-! Enlarge the core without shrinking the original domain of the tested maps. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Survey
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Type*} {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f}
    {G F : Lift E} {v x y : E} {K : Set E} {h b i j k l n : ℕ}
variable {U I : Set E} {C r : ℝ}

open MvPolynomial
variable [FiniteDimensional ℝ E] {d : Coordinates K} {s : Form E}

theorem thicken (c : Collar I U) (ic : IsCompact I) :
    ∃ J : Set E, IsCompact J ∧ I ⊆ interior J ∧ Nonempty (Collar J U) := by
  let V := Metric.thickening c.δ I
  have op : IsOpen V := Metric.isOpen_thickening
  have sub : V ⊆ U := by
    intro y hy
    obtain ⟨x,hx,near⟩ := Metric.mem_thickening_iff.mp hy
    exact by_contra fun h => near.not_ge (c.far x hx y h)
  obtain ⟨J,k,mid,small⟩ := exists_compact_between ic op (Metric.self_subset_thickening c.margin _)
  obtain ⟨δ,hδ,thick⟩ := k.exists_thickening_subset_open op small
  obtain ⟨M,hM⟩ := Metric.isBounded_iff.mp (k.isBounded.insert c.a)
  refine ⟨J,k,mid,⟨c.a,c.ext,δ,max M 1,hδ,one_pos.trans_le (le_max_right _ _),?_,?_,?_⟩⟩
  · intro x hx y hy
    exact le_of_not_gt fun h => hy (sub (thick (Metric.mem_thickening_iff.mpr ⟨x,hx,h⟩)))
  · intro x hx
    exact (hM (mem_insert _ _) (mem_insert_of_mem _ hx)).trans (le_max_left _ _)
  intro x hx y hy
  exact (hM (mem_insert_of_mem _ hx) (mem_insert_of_mem _ hy)).trans (le_max_left _ _)

structure Window (K I U : Set E) where
  J : Set E
  inside : I ⊆ interior J
  collar : Collar J U
  B : ℝ
  big : 1 ≤ B
  bound : expands K J U B
  L : ℝ
  large : 0 < L
  lip : regular J U L

theorem window [Nontrivial E] (z : QuadricDense d) (span : hull K = ⊤) (live : K.Nonempty)
    (sub : K ⊆ I) (c : Collar I U) (kc : IsCompact K) (ic : IsCompact I) :
    Nonempty (Window K I U) := by
  obtain ⟨J,k,inc,⟨cl⟩⟩ := thicken c ic
  obtain ⟨B,pb,h⟩ := expand z span live (sub.trans (inc.trans interior_subset)) cl kc k
  obtain ⟨L,pl,l⟩ := relative cl (Subset.refl J) k
  exact ⟨J,inc,cl,B,pb,h,L,pl,l⟩
end Survey
end CutOverlaps.Lorentz
end

/-! Fixed-scale tests yield exponential precision at sublinear conditional cost before the exact product argument. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Survey
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Type*} {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f}
    {G F : Lift E} {v x y : E} {K : Set E} {h b i j k l n : ℕ}
variable {U I : Set E} {C r : ℝ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] [Nontrivial E]
    {p : Process A} (ho : o ∈ Ω)
local notation "K₀" => range (Core.point f o)

open Module Bearing

theorem hidden (hp : p.Positive) (span : hull K₀ = ⊤)
    (moves : ¬ ∃ x : Option E, ∀ i, (f i).act x = x)
    (lt : q.localDimension ho p < (finrank ℝ E : ℝ)) (pr : 0 < r) :
    ∃ R : ℕ → Cells (Path A), (∀ n, (words A n).refines (R n)) ∧
      (∀ᶠ n : ℕ in atTop, Core.accurate f o n (R n) (r^n)) ∧
      Tendsto (fun n : ℕ => (q.source ho).alone p (R n) / n) atTop (𝓝 0) := by
  let e := stdOrthonormalBasis ℝ E
  haveI : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0,Module.finrank_pos⟩⟩
  obtain ⟨ex⟩ := Angles.choose_exponents (q.local_formula ho p).2
    (show q.localDimension ho p < (Fintype.card (Fin (finrank ℝ E)) : ℝ) by simpa using lt)
  obtain ⟨k,M,mark⟩ := q.marker ho span moves e p hp (sub_pos.mpr ex.below) ex.hit
  obtain ⟨N,late⟩ := q.late
  obtain ⟨T,fine⟩ := Core.directions E
  obtain ⟨s⟩ := q.sampling ho
  obtain ⟨clk⟩ := clock (q := q) ho
  let a := max 2 (clk.upper+clk.margin)
  have large : calibrated clk a := ⟨le_max_left _ _,le_max_right _ _⟩
  obtain ⟨Z,stage⟩ := stages ho clk s hp fine (q.grid_estimates ho late fine p).1 ex mark a
  have norm := s.norming ho
  exact q.exponential ho _ p late fine (fixed_tests _ norm ex.hit ex.small large stage)
    zero_lt_two norm pr

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace A] [MeasurableSingletonClass A] in
include q ho in
theorem bigger (span : hull K₀ = ⊤)
    (moves : ¬ ∃ x : Option E, ∀ i, (f i).act x = x) :
    Nonempty (Window K₀ q.I q.U) := by
  have rich := q.rich ho rfl moves
  obtain ⟨d⟩ := hull_frame rich
  let inv := q.range_forward ho
  have z := d.projective rich f inv (q.dense_words ho rfl d inv rich moves)
  exact window z span rich.1 (q.range_inside ho) q.c (q.compact_range ho) q.compact
end Survey
end CutOverlaps.Lorentz
end

/-! Exponential reports on an enlarged domain with a vanishing excess per symbol. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Lorentz
namespace Survey
open NormedSpace Phase Components SectionForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Type*} {Ω : Set E} {f : A → Lift E} {o : E} {q : Core Ω f}
    {G F : Lift E} {v x y : E} {K : Set E} {h b i j k l n : ℕ}
variable {U I : Set E} {C r : ℝ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] [Nontrivial E]
    {p : Process A} (ho : o ∈ Ω)
local notation "K₀" => range (Core.point f o)

open Module Bearing

theorem reports (hp : p.Positive) (span : hull K₀ = ⊤)
    (moves : ¬ ∃ x : Option E, ∀ i, (f i).act x = x)
    (lt : q.localDimension ho p < (finrank ℝ E : ℝ)) (W : Window K₀ q.I q.U)
    (C : ℝ) :
    ∃ R : ℕ → Cells (Path A), (∀ n, (words A n).refines (R n)) ∧
      (∀ᶠ n : ℕ in atTop, ∀ x y, y ∈ (R n).atPoint x →
        bounded W.J (multiply f n x) (multiply f n y) (tolerance (C*n))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        entropyOf p (R n) ≤ n * ((q.source ho).projection p + ε)) := by
  have pb := zero_lt_one.trans_le W.big
  have pr : 0 < tolerance C / W.B := div_pos (by unfold tolerance; positivity) pb
  obtain ⟨R,tr,ok,low⟩ := hidden ho hp span moves lt pr
  refine ⟨R,tr,?_,?_⟩
  · filter_upwards [ok,eventually_ge_atTop 1] with n good hn x y hy z hz
    have a := W.bound _ _ (q.admissible n x) (q.admissible n y) _ (good x y hy) z hz
    apply a.trans
    have bn : W.B ≤ W.B^n := by simpa using pow_le_pow_right₀ W.big hn
    rw [div_pow, ← mul_div_assoc,div_le_iff₀ (by positivity : 0 < W.B^n)]
    unfold tolerance
    rw [← neg_mul, Real.rpow_mul_natCast (by norm_num), mul_comm W.B]
    exact mul_le_mul_of_nonneg_left bn (by positivity)
  intro ε pe
  have h := (q.information_limit ho p).add low
  rw [add_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_of_pos_right _ pe)),
    eventually_gt_atTop (0 : ℕ)] with n a nn
  have b : entropyOf p (R n) - (q.source ho).alone p (R n) ≤
      (q.source ho).pointInfo p n := Core.info_refines p (q.source ho) (tr n)
  change _ / (n:ℝ) + _ / (n:ℝ) < _ at a
  rw [← add_div,div_lt_iff₀ (by positivity : 0 < (n:ℝ)),mul_comm] at a
  exact (sub_le_iff_le_add.mp b).trans a.le
end Survey
end CutOverlaps.Lorentz
end
