import CutOverlaps.SurveyReports

/-! All products up to a given length, allowing the empty product and two different lengths. -/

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

abbrev Short (A : Type*) (n : ℕ) := (i : Fin (n+1)) × Word A i.val

variable [Fintype A] [Nonempty A]

theorem count (n : ℕ) :
    Fintype.card (Short A n) ≤ 2 ^ ((Fintype.card A+1)*n) := by
  unfold Short
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _i : Fin (n+1), 2 ^ (Fintype.card A*n) := by
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [Word,Fintype.card_fun,Fintype.card_fin,pow_mul]
      exact (Nat.pow_le_pow_right Fintype.card_pos (Nat.le_of_lt_succ i.isLt)).trans
        (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      rw [add_mul (Fintype.card A) 1 n,one_mul,pow_add,mul_comm (2^(Fintype.card A*n))]
      exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := n))

def tests (A : Type*) [Fintype A] := 2*(Fintype.card A+1) + 2

theorem reserve (n : ℕ) (hn : 0 < n) :
    (Fintype.card (Short A n × Short A n) : ℝ) * period (tests A*n) ≤ 1/4 := by
  rw [period,tolerance_nat,div_pow,one_pow,← div_eq_mul_one_div,div_le_div_iff₀
    (by positivity) (by norm_num), one_mul]
  norm_cast
  rw [tests,add_mul,pow_add,Fintype.card_prod,mul_assoc 2,mul_comm 2 ((Fintype.card A+1)*n),pow_mul,sq]
  refine Nat.mul_le_mul (Nat.mul_le_mul (count n) (count n)) ?_
  exact (show 4 = (2:ℕ)^2 by decide).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hn))
end Survey
end CutOverlaps.Lorentz
end

/-! Absorb the cost of an arbitrary linear-length prefix into one fixed exponential. -/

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

theorem price (big : 1 ≤ C) (pb : 1 ≤ r) (b : ℕ) :
    ∃ j : ℕ, 0 < j ∧ ∀ n : ℕ, 0 < n → period (j*n) * (4*r*C^(b*n)) ≤ 1 := by
  obtain ⟨j,h⟩ := pow_unbounded_of_one_lt (4*r*C^b) (by norm_num : (1:ℝ) < 2)
  have c := zero_lt_one.trans_le big
  have rr : 1 ≤ 4*r := by linarith
  have pj : 0 < j := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,pow_zero] at h
    exact h.not_ge (one_le_mul_of_one_le_of_one_le rr (one_le_pow₀ big))
  refine ⟨j,pj,fun n hn => ?_⟩
  rw [period,tolerance_nat,div_pow,one_pow,div_mul_eq_mul_div,one_mul,
    div_le_iff₀ (by positivity),one_mul,pow_mul,pow_mul]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) h.le n)
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact le_self_pow₀ rr hn.ne'
end Survey
end CutOverlaps.Lorentz
end

/-! A common positive-probability prefix for every pair of short products. -/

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

variable [FiniteDimensional ℝ E] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Process A} (ho : o ∈ Ω)
local notation "K₀" => range (Core.point f o)
open Core

theorem sweep {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {D : Set α}
    (g : ι → α → Prop) (base : μ.real Dᶜ ≤ 1/4)
    (miss : ∀ i, μ.real {x | x ∈ D ∧ ¬g i x} ≤ r)
    (cap : (Fintype.card ι : ℝ) * r ≤ 1/4)
    (hm : MeasurableSet {x | ∀ i, g i x}) :
    1/2 ≤ μ.real {x | ∀ i, g i x} := by
  let bad := fun i => {x | x ∈ D ∧ ¬g i x}
  have sub : {x | ∀ i, g i x}ᶜ ⊆ Dᶜ ∪ ⋃ i ∈ Finset.univ, bad i := by
    intro x hx
    by_cases h : x ∈ D
    · right
      obtain ⟨i,hi⟩ := not_forall.mp hx
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_univ _,h,hi⟩
    exact Or.inl h
  have rare : μ.real (⋃ i ∈ Finset.univ, bad i) ≤ 1/4 := by
    apply (measureReal_biUnion_finset_le _ _).trans
    apply (Finset.sum_le_sum (fun i _ => miss i)).trans
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using cap
  have le := ((measureReal_mono sub (measure_ne_top μ _)).trans
    (measureReal_union_le _ _)).trans (add_le_add base rare)
  rw [measureReal_compl hm,probReal_univ] at le
  linarith

def good (f : A → Lift E) (o : E) (n : ℕ) {h : ℕ} (w : Word A h) :=
  ∀ i : Short A n × Short A n,
    uniformOn (range (Core.point f o)) (Pulse.word f i.1.2 * Pulse.word f w) (Pulse.word f i.2.2 * Pulse.word f w)

include ho in
theorem screen (hp : p.Positive) (s : Samples q o) :
    ∃ b : ℕ, ∀ n : ℕ, 0 < n →
      1/2 ≤ (p.law.map (block 0 (b*n))).real {w | good f o n w} := by
  obtain ⟨B,a⟩ := s.prefix ho p hp
  refine ⟨B * tests A, ?_⟩
  intro n hn
  have pos : 0 < tests A := by unfold tests; omega
  rw [mul_assoc]
  obtain ⟨D,_,loss,miss⟩ := a _ (Nat.mul_pos pos hn)
  let g := fun (i : Short A n × Short A n) (w : Word A (B*(tests A*n))) =>
    uniformOn K₀ (Pulse.word f i.1.2 * Pulse.word f w) (Pulse.word f i.2.2 * Pulse.word f w)
  letI : IsProbabilityMeasure (p.law.map (block 0 (B*(tests A*n)))) :=
    Measure.isProbabilityMeasure_map (measurable_block _ _).aemeasurable
  exact sweep _ g loss (fun i => miss _ _ (Pulse.insideU q i.1.2) (Pulse.insideU q i.2.2))
    (reserve n hn) (toFinite _).measurableSet
end Survey
end CutOverlaps.Lorentz
end

/-! A relative derivative estimate for a composite follows by applying the difference estimate to the two full products. -/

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

variable [FiniteDimensional ℝ E] {H : Lift E}

omit [FiniteDimensional ℝ E] in
theorem delta_mul (F G : Lift E) (t : H.forward U) (hx : x ∈ U) :
    delta (F*H) (G*H) x = delta F G (evaluate H.act x) := by
  rw [delta,delta,Lift.eval_mul _ _ t hx,Lift.eval_mul _ _ t hx]

theorem derivative (W : Window K I U) (a : F.forward U) (b : G.forward U)
    (t : H.forward U) (s : 0 ≤ r) (lim : ∀ x ∈ W.J, ‖delta F G (evaluate H.act x)‖ ≤ r)
    (hx : x ∈ interior W.J) :
    DifferentiableAt ℝ (delta F G ∘ evaluate H.act) x ∧
    ‖fderiv ℝ (delta F G ∘ evaluate H.act) x‖ ≤ W.L * r := by
  have sub := W.collar.sub
  have eq (z : E) (hz : z ∈ W.J) :
      (delta F G ∘ evaluate H.act) z = delta (F*H) (G*H) z :=
    (delta_mul F G t (sub hz)).symm
  have fwd := F.forward_mul a t
  have gwd := G.forward_mul b t
  have near := mem_interior_iff_mem_nhds.mp hx
  have mem := interior_subset hx
  have inU := sub mem
  have df {R : Lift E} (ok : R.forward U) : DifferentiableAt ℝ (evaluate R.act) x :=
    (R.value_smooth (R.regular ok inU)).congr_of_eventuallyEq (R.germ ok inU)
  refine ⟨((df fwd).sub (df gwd)).congr_of_eventuallyEq (eventually_of_mem near eq),?_⟩
  have sz : bounded W.J (F*H) (G*H) r := by
    intro z hz
    rw [dist_eq_norm]
    exact (congrArg norm (eq z hz).symm).le.trans (lim z hz)
  apply norm_fderiv_le_of_lip' ℝ (mul_nonneg W.large.le s)
  filter_upwards [near] with y hy
  rw [eq y hy,eq x mem,← dist_eq_norm,← dist_eq_norm]
  exact W.lip _ _ fwd gwd _ sz _ hy _ mem
end Survey
end CutOverlaps.Lorentz
end

/-! The last letters simultaneously pull the entire original domain into the core and close to the limit set. -/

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

variable [FiniteDimensional ℝ E] [Fintype A] [Nonempty A] (ho : o ∈ Ω)
local notation "K₀" => range (Core.point f o)
open Core

omit [FiniteDimensional ℝ E] [Fintype A] [Nonempty A] in
include q in
theorem incoming (w : Word A (n+1)) (hx : x ∈ Ω) :
    evaluate (Pulse.word f w).act x ∈ q.I := by
  rw [Pulse.word,List.ofFn_succ',List.concat_eq_append,product_append]
  simp only [product,mul_one,Lift.eval_mul _ _ (q.global _) hx]
  exact Lift.eval_mem _ (product_forward _ q.acts _) (Lift.land_eval _ (q.lands _) hx).1

omit [Fintype A] in
include q ho in
theorem near (w : Word A (n+1)) (hx : x ∈ Ω) :
    ∃ z ∈ K₀, dist (evaluate (Pulse.word f w).act x) z ≤ q.error n := by
  obtain ⟨y,hy⟩ := range_nonempty (Core.point f o)
  refine ⟨_,Lift.eval_mem _ (product_forward f (q.range_forward ho) (List.ofFn w)) hy,?_⟩
  have a := q.close_domain n (MobiusOverlaps.Cuts.extend w) hx (q.inside (q.range_inside ho hy))
  rw [←product_path,read_extend] at a
  exact a
end Survey
end CutOverlaps.Lorentz
end

/-! A pair screened on the attractor has comparable values throughout the entire original domain after a sufficiently long tail. -/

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

variable [FiniteDimensional ℝ E] [Fintype A] [Nonempty A] (ho : o ∈ Ω)
local notation "K₀" => range (Core.point f o)
open Core

include ho in
theorem sandwich (W : Window K₀ q.I q.U) (a : F.forward q.U) (b : G.forward q.U)
    (ok : uniformOn K₀ F G) (small : W.L * W.B * q.error n ≤ 1/4)
    (w : Word A (n+1)) (hx : x ∈ Ω) :
    heightDiff K₀ F G ≤ 4 * ‖delta F G (evaluate (Pulse.word f w).act x)‖ ∧
    ‖delta F G (evaluate (Pulse.word f w).act x)‖ ≤ W.B * heightDiff K₀ F G := by
  obtain ⟨_,_,h⟩ := peaks ho a b
  have e := W.bound _ _ a b _ h
  have sub : q.I ⊆ W.J := W.inside.trans interior_subset
  have hx' := sub (incoming (q := q) w hx)
  refine ⟨?_,e.norm hx'⟩
  obtain ⟨z,hz,close⟩ := near (q := q) ho w hx
  have hz' := sub (q.range_inside ho hz)
  have nn := height_nonneg ho a b
  have pl := W.large
  have pb := zero_lt_one.trans_le W.big
  have d := W.lip _ _ a b _ e _ hx' z hz'
  have u : ‖delta F G z‖ - ‖delta F G (evaluate (Pulse.word f w).act x)‖ ≤
      1/4 * heightDiff K₀ F G := by
    apply (norm_sub_norm_le _ _).trans
    rw [← dist_eq_norm,dist_comm]
    apply d.trans
    apply (mul_le_mul_of_nonneg_left close (by positivity)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right small nn)
    exact le_of_eq (by ring)
  linarith [ok z hz]
end Survey
end CutOverlaps.Lorentz
end

/-! The same comparison works at every original base point and for every continuation of the screened prefix. -/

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

variable [FiniteDimensional ℝ E] [Fintype A] [Nonempty A] (ho : o ∈ Ω)
local notation "K₀" => range (Core.point f o)
open Core

include ho in
theorem ratio (s : Samples q o) (W : Window K₀ q.I q.U)
    (a : F.forward q.U) (b : G.forward q.U)
    (u : Word A h) (ok : uniformOn K₀ (F*Pulse.word f u) (G*Pulse.word f u))
    (small : W.L * W.B * q.error n ≤ 1/4) (w : Word A (n+1)) (hx : x ∈ Ω) :
    let H := Pulse.word f u * Pulse.word f w
    (∀ y ∈ W.J, ‖delta F G y‖ ≤ (4*W.B*s.C^h) * ‖delta F G (evaluate H.act x)‖) ∧
    (∀ y ∈ Ω, ‖delta F G (evaluate H.act y)‖ ≤ 4*W.B * ‖delta F G (evaluate H.act x)‖) := by
  intro H
  have t := Pulse.insideU q u
  have one := F.forward_mul a t
  have two := G.forward_mul b t
  let M := heightDiff K₀ (F*Pulse.word f u) (G*Pulse.word f u)
  have both (y : E) (hy : y ∈ Ω) :
      M ≤ 4 * ‖delta F G (evaluate H.act y)‖ ∧ ‖delta F G (evaluate H.act y)‖ ≤ W.B*M := by
    have inside := q.c.sub (incoming (q := q) w hy)
    have fwd : (Pulse.word f w).forward Ω := product_forward f q.global _
    dsimp only [H]
    rw [Lift.eval_mul _ _ fwd hy,←delta_mul F G t inside]
    exact sandwich ho W one two ok small w hy
  have low := (both x hx).1
  have pb := zero_lt_one.trans_le W.big
  have pc := zero_lt_one.trans_le s.one
  constructor
  · intro y hy
    have cost : heightDiff K₀ F G ≤ s.C^h * M := by
      simpa only [List.length_ofFn] using s.decrease ho a b (List.ofFn u)
    obtain ⟨_,_,bound⟩ := peaks ho a b
    apply ((W.bound _ _ a b _ bound).norm hy).trans
    apply (mul_le_mul_of_nonneg_left (cost.trans (mul_le_mul_of_nonneg_left low
      (pow_nonneg pc.le _))) pb.le).trans
    exact le_of_eq (by ring)
  intro y hy
  apply (both y hy).2.trans
  exact (mul_le_mul_of_nonneg_left low pb.le).trans_eq (by ring)
end Survey
end CutOverlaps.Lorentz
end

/-! Pointwise comparisons and a genuine Fréchet derivative on an open neighborhood. -/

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

variable [FiniteDimensional ℝ E] [Fintype A] [Nonempty A] (ho : o ∈ Ω)
local notation "K₀" => range (Core.point f o)
open Core

def visible (Ω V : Set E) (F G H : Lift E) (C ε : ℝ) : Prop :=
  ∀ x ∈ Ω,
    (∀ y ∈ V, ε * ‖delta F G y‖ ≤ ‖delta F G (evaluate H.act x)‖) ∧
    (∀ y ∈ Ω, ‖delta F G (evaluate H.act y)‖ ≤ C * ‖delta F G (evaluate H.act x)‖) ∧
    (∀ y ∈ V, DifferentiableAt ℝ (delta F G ∘ evaluate H.act) y ∧
      ‖fderiv ℝ (delta F G ∘ evaluate H.act) y‖ ≤ C * ‖delta F G (evaluate H.act x)‖)

def factor (W : Window K I U) := max (4*W.B) (W.L*(4*W.B))

include ho in
theorem see (s : Samples q o) (W : Window K₀ q.I q.U)
    (a : F.forward q.U) (b : G.forward q.U)
    (u : Word A h) (ok : uniformOn K₀ (F*Pulse.word f u) (G*Pulse.word f u))
    (small : W.L * W.B * q.error n ≤ 1/4) (w : Word A (n+1))
    (nn : 0 ≤ r) (price : r * (4*W.B*s.C^h) ≤ 1) :
    visible Ω (interior W.J) F G (Pulse.word f u * Pulse.word f w) (factor W) r := by
  intro x hx
  obtain ⟨low,glob⟩ := ratio ho s W a b u ok small w hx
  have pb := zero_lt_one.trans_le W.big
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · apply (mul_le_mul_of_nonneg_left (low y (interior_subset hy)) nn).trans
    rw [←mul_assoc]
    exact mul_le_of_le_one_left (norm_nonneg _) price
  · exact (glob y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hf := (Pulse.word f u).forward_mul (Pulse.insideU q u) (Pulse.insideU q w)
  have lim := fun z (hz : z ∈ W.J) => glob z (q.outer (W.collar.sub hz))
  obtain ⟨d,le⟩ := derivative W a b hf (mul_nonneg (by positivity) (norm_nonneg _)) lim hy
  refine ⟨d,le.trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
end Survey
end CutOverlaps.Lorentz
end

/-! All pairs may be tested simultaneously, even those of unequal lengths. -/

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

variable [FiniteDimensional ℝ E] [Fintype A] [Nonempty A] (ho : o ∈ Ω)
local notation "K₀" => range (Core.point f o)
open Core

def everyone (f : A → Lift E) (Ω V : Set E) (H : Lift E) (n : ℕ) (C ε : ℝ) : Prop :=
  ∀ i ≤ n, ∀ j ≤ n, ∀ u : Word A i, ∀ w : Word A j,
    visible Ω V (Pulse.word f u) (Pulse.word f w) H C ε

include ho in
theorem universal (s : Samples q o) (W : Window K₀ q.I q.U)
    (small : W.L * W.B * q.error n ≤ 1/4)
    (nn : 0 ≤ r) (fee : r * (4*W.B*s.C^h) ≤ 1)
    (x : Path A) (ok : good f o (n+1) (block 0 h x)) :
    everyone f Ω (interior W.J) (Pulse.word f (block 0 (h+(n+1)) x)) (n+1) (factor W) r := by
  rw [Pulse.segment h (n+1) x,Pulse.joined]
  intro i hi j hj u w
  let l : Short A (n+1) := ⟨⟨i,Nat.lt_succ_of_le hi⟩,u⟩
  let k : Short A (n+1) := ⟨⟨j,Nat.lt_succ_of_le hj⟩,w⟩
  exact see ho s W (Pulse.insideU q u) (Pulse.insideU q w) _ (ok (l,k)) small _ nn fee
end Survey
end CutOverlaps.Lorentz
end

/-! The prefix event transfers to the original word marginal, without conditioning on the suffix. -/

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

variable [FiniteDimensional ℝ E] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Process A} (ho : o ∈ Ω)
local notation "K₀" => range (Core.point f o)
open Core

include ho in
theorem transfer (s : Samples q o) (W : Window K₀ q.I q.U)
    (small : W.L * W.B * q.error n ≤ 1/4)
    (nn : 0 ≤ r) (fee : r * (4*W.B*s.C^h) ≤ 1)
    (ok : 1/2 ≤ (p.law.map (block 0 h)).real {w | good f o (n+1) w}) :
    1/2 ≤ (p.law.map (block 0 (h+(n+1)))).real
      {w | everyone f Ω (interior W.J) (Pulse.word f w) (n+1) (factor W) r} := by
  have law (m : ℕ) (B : Set (Word A m)) :
      (p.law.map (block 0 m)).real B = p.law.real (block 0 m ⁻¹' B) := by
    rw [Measure.real,Measure.map_apply (measurable_block _ _) (toFinite B).measurableSet]
    rfl
  rw [law] at ok ⊢
  exact ok.trans (measureReal_mono (fun x hx => universal ho s W small nn fee x hx))

include ho in
theorem marginal (hp : p.Positive) (s : Samples q o) (W : Window K₀ q.I q.U) :
    ∃ m j : ℕ, 0 < m ∧ 0 < j ∧ ∀ᶠ n : ℕ in atTop,
      1/2 ≤ (p.law.map (block 0 (m*n))).real
        {w | everyone f Ω (interior W.J) (Pulse.word f w) n (factor W) (period (j*n))} := by
  obtain ⟨b,ok⟩ := screen ho hp s
  obtain ⟨j,pj,fee⟩ := price s.one W.big b
  have t := q.small.const_mul (W.L*W.B)
  rw [mul_zero] at t
  obtain ⟨k,late⟩ := eventually_atTop.1 (t.eventually (ge_mem_nhds
    (by norm_num : (0:ℝ) < 1/4)))
  refine ⟨b+1,j,Nat.succ_pos b,pj,?_⟩
  filter_upwards [eventually_ge_atTop (k+1)] with n hn
  obtain _ | n := n
  · omega
  rw [add_mul b,one_mul]
  exact transfer ho s W (late n (by omega)) (period_pos _).le
    (fee _ (Nat.succ_pos n)) (ok _ (Nat.succ_pos n))
end Survey
end CutOverlaps.Lorentz
end

/-! Reports at every length, and simultaneous localization for the original word law. Neither uses the exact entropy identity. -/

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

open Module

theorem precision (hp : p.Positive) (span : hull K₀ = ⊤)
    (moves : ¬ ∃ x : Option E, ∀ i, (f i).act x = x)
    (lt : q.localDimension ho p < (finrank ℝ E : ℝ)) :
    ∃ V : Set E, IsOpen V ∧ q.I ⊆ V ∧ ∀ C : ℝ,
      ∃ R : ℕ → Cells (Path A), (∀ n, (words A n).refines (R n)) ∧
        (∀ n x y, y ∈ (R n).atPoint x →
          bounded V (multiply f n x) (multiply f n y) (tolerance (C*n))) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
          entropyOf p (R n) ≤ n * ((q.source ho).projection p + ε)) := by
  obtain ⟨W⟩ := bigger (q := q) ho span moves
  refine ⟨interior W.J,isOpen_interior,W.inside,fun C => ?_⟩
  obtain ⟨R,tr,ok,low⟩ := reports ho hp span moves lt W C
  obtain ⟨k,late⟩ := eventually_atTop.1 ok
  refine ⟨fun n => if k ≤ n then R n else words A n,?_,?_,?_⟩
  · intro n
    dsimp only
    split
    · exact tr n
    exact fun _ _ h => h
  · intro n x y
    dsimp only
    split
    next hn => exact fun h z hz => late n hn x y h z (interior_subset hz)
    intro hy z _
    have eq : block 0 n y = block 0 n x := hy
    rw [multiply_depends _ n eq,dist_self]
    exact (tolerance_pos _).le
  intro ε pe
  filter_upwards [low ε pe,eventually_ge_atTop k] with n ok hn
  rwa [if_pos hn]

omit [MeasurableSpace E] [BorelSpace E] in
include q ho in
theorem localization (hp : p.Positive) (span : hull K₀ = ⊤)
    (moves : ¬ ∃ x : Option E, ∀ i, (f i).act x = x) :
    ∃ V : Set E, IsOpen V ∧ q.I ⊆ V ∧ V ⊆ Ω ∧
      ∃ m j : ℕ, ∃ C : ℝ, 0 < m ∧ 0 < j ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        1/2 ≤ (p.law.map (block 0 (m*n))).real
          {w | everyone f Ω V (Pulse.word f w) n C (period (j*n))} := by
  obtain ⟨W⟩ := bigger (q := q) ho span moves
  obtain ⟨s⟩ := q.sampling ho
  obtain ⟨m,j,pm,pj,ok⟩ := marginal ho hp s W
  have pb := zero_lt_one.trans_le W.big
  exact ⟨interior W.J,isOpen_interior,W.inside,interior_subset.trans (W.collar.sub.trans q.outer),
    m,j,factor W,pm,pj,lt_of_lt_of_le (by positivity) (le_max_left _ _),ok⟩
end Survey
end CutOverlaps.Lorentz
end
