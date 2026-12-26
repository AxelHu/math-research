import CutOverlaps.PassageEndpoints
import CutOverlaps.PassageReverse
import CutOverlaps.PassageStabilizer
import Mathlib.Probability.Kernel.CondDistrib

/-! Deleting a block preserves the reference law of the independent halves. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [MeasurableSpace A] {p : Law A} {n : ℕ}

theorem past_mp (p : Law A) : MeasurePreserving past p.μ p.pair.fst := by
  refine ⟨past_m,?_⟩
  rw [Law.pair,Measure.fst,Measure.map_map measurable_fst (CommonStates.Process.m_cut _)]
  rfl

theorem future_mp (p : Law A) : MeasurePreserving future p.μ p.pair.snd := by
  refine ⟨future_m,?_⟩
  rw [Law.pair,Measure.snd,Measure.map_map measurable_snd (CommonStates.Process.m_cut _)]
  rfl

def dropEnds (n : ℕ) (s : Bridge.Ends A) : Bridge.Ends A :=
  (s.1,fun i => s.2 (i+n))

theorem drop_m (n : ℕ) : Measurable (dropEnds (A := A) n) :=
  measurable_fst.prodMk (measurable_pi_lambda _ fun i => (measurable_pi_apply (i+n)).comp measurable_snd)

omit [MeasurableSpace A] in
theorem drop_cut (x : Path A) (n : ℕ) :
    dropEnds n (CommonStates.Process.cut 0 x) = Bridge.ends n x := by
  apply Prod.ext
  · rfl
  funext i
  change future x (i+n) = future (shift n x) i
  simp [shift]

theorem drop_mp (p : Law A) (n : ℕ) :
    MeasurePreserving (dropEnds n) (independent p) (independent p) := by
  let D : Stream A → Stream A := fun s i => s (i+n)
  have m : Measurable D := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have mp : MeasurePreserving D p.pair.snd p.pair.snd := by
    refine ⟨m,?_⟩
    have e : D ∘ future = future ∘ shift (n:ℤ) := by
      funext x
      exact congrArg Prod.snd (drop_cut x n)
    rw [←(future_mp p).map_eq,Measure.map_map m future_m,e,←Measure.map_map future_m
      (measurable_shift _),(p.moves n).map_eq]
  exact (MeasurePreserving.id p.pair.fst).prod mp

theorem ends_ac (p : Law A) (n : ℕ) : p.μ.map (Bridge.ends n) ≪ independent p := by
  have h := p.domination.map (drop_m n)
  change p.pair.map (dropEnds n) ≪ (independent p).map (dropEnds n) at h
  rw [Law.pair,Measure.map_map (drop_m _) (CommonStates.Process.m_cut _),
    (drop_mp p n).map_eq,show dropEnds n ∘ CommonStates.Process.cut 0 =
      Bridge.ends (A := A) n from funext fun x => drop_cut x n] at h
  exact h
end CutOverlaps.History.Junction.Rotor
end

/-! Reference law and nesting for the two ends with a right Haar coordinate. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [MeasurableSpace A] {p : Law A} {n : ℕ}

variable [Group K]

def travel (U : A → K) (n : ℕ) (u : Stream A) := R U n (Bridge.rightPad u)

def seen (U : A → K) (n : ℕ) (u : Bridge.Ends A × K) :=
  (dropEnds n u.1,u.2 * travel U n u.1.2)

omit [MeasurableSpace A] in
theorem travel_future (U : A → K) (n : ℕ) (x : Path A) :
    travel U n (future x) = R U n x := by
  have e := congrArg Prod.snd (same_view U n (future_pad (future x)) 1)
  simpa only [view,one_mul] using e

omit [MeasurableSpace A] in
theorem seen_cut (U : A → K) (n : ℕ) (x : Path A) (g : K) :
    seen U n (CommonStates.Process.cut 0 x,g) = (Bridge.ends n x,g * R U n x) := by
  exact Prod.ext (drop_cut x n) (congrArg (g * ·) (travel_future U n x))

variable [MeasurableSingletonClass A] [Countable A] [TopologicalSpace K]
    [IsTopologicalGroup K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

theorem seen_m (U : A → K) (n : ℕ) : Measurable (seen U n) :=
  ((drop_m n).comp measurable_fst).prodMk (measurable_snd.mul
    ((R_m U n).comp (Bridge.rightPad_m.comp (measurable_snd.comp measurable_fst))))

theorem seen_mp [CompactSpace K] (U : A → K) (p : Law A) (ζ : Measure K)
    [ζ.IsHaarMeasure] (n : ℕ) :
    MeasurePreserving (seen U n) ((independent p).prod ζ) ((independent p).prod ζ) := by
  letI := right ζ
  exact (drop_mp p n).skew_product (g:=fun u g => g * travel U n u.2)
    (seen_m U n).snd (ae_of_all _ fun _ => (measurePreserving_mul_right ζ _).map_eq)

theorem seen_decreasing (U : A → K) : Decreasing (seen U) := by
  refine ⟨seen_m U,?_⟩
  have e (n : ℕ) : seen U (n+1) = seen U 1 ∘ seen U n := by
    funext z
    have t : future (shift (n:ℤ) (Bridge.rightPad z.1.2)) = (dropEnds n z.1).2 := by
      funext i
      change future _ i = z.1.2 (i+n)
      simp [shift,Bridge.rightPad]
      rw [←Nat.cast_add,Int.toNat_natCast]
    refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) ?_
    · change z.1.2 (i+(n+1)) = z.1.2 (i+1+n)
      exact congrArg z.1.2 (show i+(n+1) = i+1+n by omega)
    change z.2 * R U (n+1) (Bridge.rightPad z.1.2) = z.2 * R U n (Bridge.rightPad z.1.2) *
      travel U 1 (dropEnds n z.1).2
    rw [R_add,mul_assoc,←t,travel_future]
  rintro n _ ⟨S,h,rfl⟩
  rw [e]
  exact ⟨_,(seen_m U 1) h,rfl⟩
end CutOverlaps.History.Junction.Rotor
end

/-! The finite two-ends kernel, including at points of zero or infinite Radon–Nikodym derivative. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [MeasurableSpace A] {p : Law A} {n : ℕ}

def massFn (p : Law A) (n : ℕ) (z : Bridge.Ends A) : ℝ :=
  ((p.μ.map (Bridge.ends n)).rnDeriv (independent p) z).toReal

theorem mass_m (p : Law A) (n : ℕ) : Measurable (massFn p n) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

theorem mass_nonneg (p : Law A) (n : ℕ) (z : Bridge.Ends A) : 0 ≤ massFn p n z :=
  ENNReal.toReal_nonneg

theorem mass_i (p : Law A) (n : ℕ) : Integrable (massFn p n) (independent p) :=
  Measure.integrable_toReal_rnDeriv

theorem mass_total (p : Law A) (n : ℕ) : (∫ z, massFn p n z ∂independent p) = 1 := by
  haveI : IsProbabilityMeasure (p.μ.map (Bridge.ends n)) :=
    Measure.isProbabilityMeasure_map (Bridge.ends_m _).aemeasurable
  simpa [smul_eq_mul,massFn] using
    (integral_rnDeriv_smul (f := fun _ => (1:ℝ)) (ends_ac p n))

variable [Group K] [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {U : A → K} {a : A} {ζ : Measure K}

def posterior (p : Law A) (U : A → K) (n : ℕ) :=
  condDistrib (R U n) (Bridge.ends n) p.μ

instance posterior_prob (p : Law A) (U : A → K) (n : ℕ) :
    IsMarkovKernel (posterior p U n) := by unfold posterior; infer_instance

def weighted (p : Law A) (U : A → K) (n : ℕ) (z : Bridge.Ends A) :=
  ENNReal.ofReal (massFn p n z) • posterior p U n z

instance weighted_finite (p : Law A) (U : A → K) (n : ℕ) (z : Bridge.Ends A) :
    IsFiniteMeasure (weighted p U n z) := by
  constructor
  simp [weighted,Measure.smul_apply]

theorem weighted_m (p : Law A) (U : A → K) (n : ℕ) (D : Set K) (h : MeasurableSet D) :
    Measurable fun z => weighted p U n z D := by
  exact (mass_m p n).ennreal_ofReal.mul ((posterior p U n).measurable_coe h)

theorem rescale (p : Law A) (U : A → K) (n : ℕ) (z : Bridge.Ends A) (φ : K → ℝ) :
    (∫ r, φ r ∂weighted p U n z) = massFn p n z * ∫ r, φ r ∂posterior p U n z := by
  rw [weighted,integral_smul_measure,ENNReal.toReal_ofReal (mass_nonneg _ _ _),smul_eq_mul]

theorem weighted_mass (p : Law A) (U : A → K) (n : ℕ) (z : Bridge.Ends A) :
    (weighted p U n z).real univ = massFn p n z := by
  simp [Measure.real,weighted,Measure.smul_apply,ENNReal.toReal_ofReal (mass_nonneg _ _ _)]
end CutOverlaps.History.Junction.Rotor
end

/-! A right translate by the observed coordinate converts phase averaging exactly into the initial subgroup average. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [MeasurableSpace A] {p : Law A} {n : ℕ}

variable [Group K] [MetricSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] {U : A → K} {a : A} {ζ : Measure K}
    {ν : Measure (N U)} {φ : K → ℝ}

omit [MeasurableSpace A]

def initial (U : A → K) (ν : Measure (N U)) (φ : K → ℝ) (g : K) :=
  ∫ v, φ (v.val * g⁻¹) ∂ν

def phaseMean (U : A → K) (a : A) (ν : Measure (N U)) (φ : K → ℝ)
    (n : ℕ) (g : K) := ∫ r, φ (r * g⁻¹) ∂phaseLaw U a ν n

variable [IsProbabilityMeasure ν]

theorem initial_m [SecondCountableTopology K] (m : Measurable φ) : Measurable (initial U ν φ) := by
  have f : Measurable fun x : K × N U => φ (x.2.val * x.1⁻¹) :=
    m.comp ((measurable_subtype_coe.comp measurable_snd).mul measurable_fst.inv)
  exact f.stronglyMeasurable.integral_prod_right'.measurable

theorem phaseMean_m [SecondCountableTopology K] (m : Measurable φ) : Measurable (phaseMean U a ν φ n) := by
  have f : Measurable fun x : K × K => φ (x.2 * x.1⁻¹) :=
    m.comp (measurable_snd.mul measurable_fst.inv)
  exact f.stronglyMeasurable.integral_prod_right'.measurable

omit [BorelSpace K] in
theorem initial_b (b : ∀ g, |φ g| ≤ 1) (g : K) : |initial U ν φ g| ≤ 1 := by
  simpa [initial] using (bounded_integral (μ:=ν) (fun v => b (v.val*g⁻¹)))

theorem phaseMean_b (b : ∀ g, |φ g| ≤ 1) (g : K) : |phaseMean U a ν φ n g| ≤ 1 := by
  simpa [phaseMean] using (bounded_integral (μ:=phaseLaw U a ν n) (fun r => b (r*g⁻¹)))

omit [IsProbabilityMeasure ν] in
theorem phase_shift [CompactSpace K] [ν.IsHaarMeasure] (a : A)
    (m : Measurable φ) (n : ℕ) (u : Stream A) (g : K) :
    phaseMean U a ν φ n (g * travel U n u) = initial U ν φ g := by
  let l := (g * travel U n u)⁻¹
  have w : QuotientGroup.mk' (N U) (travel U n u) = angle U a ^ n := by
    exact word_angle U a (n:=n) (fun i => Bridge.rightPad u (i.val:ℤ))
  have e : (phaseLaw U a ν n).map (fun r => 1*r*l) =
      (translate U ν 1).map (fun r => 1*r*g⁻¹) := by
    change (translate U ν ((U a)^n)).map (fun r => 1*r*l) = _
    rw [translate_both,translate_both,one_mul,one_mul,one_mul]
    apply translate_eq
    unfold l
    rw [map_mul,map_pow,map_inv,map_mul,w,mul_inv_rev,map_inv]
    exact mul_inv_cancel_left _ _
  have ml (t : K) : Measurable (fun r : K => 1*r*t) :=
    (measurable_const.mul measurable_id).mul measurable_const
  have h := congrArg (fun μ : Measure K => ∫ r, φ r ∂μ) e
  change (∫ r, φ r ∂(phaseLaw U a ν n).map (fun r => 1*r*l)) =
    ∫ r, φ r ∂(translate U ν 1).map (fun r => 1*r*g⁻¹) at h
  rw [integral_map (ml _).aemeasurable m.aestronglyMeasurable,
      integral_map (ml _).aemeasurable m.aestronglyMeasurable,translate,
      integral_map (translate_m U 1).aemeasurable (show Measurable (fun r : K => φ (1*r*g⁻¹)) from m.comp (ml g⁻¹)).aestronglyMeasurable] at h
  simpa only [one_mul,phaseMean,initial,l] using h

end CutOverlaps.History.Junction.Rotor
end

/-! Integration against the finite kernel is integration against the actual pair of ends and the intervening rotation. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [MeasurableSpace A] {p : Law A} {n : ℕ}

variable [Group K] [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {U : A → K} {a : A} {ζ : Measure K}

variable [Countable A] [MeasurableSingletonClass A]

theorem integrate_weighted (p : Law A) (U : A → K) (n : ℕ)
    {F : Bridge.Ends A × K → ℝ} (m : Measurable F) (b : ∀ z, |F z| ≤ 1) :
    (∫ z, ∫ r, F (z,r) ∂weighted p U n z ∂independent p) =
      ∫ x, F (Bridge.ends n x,R U n x) ∂p.μ := by
  let κ := posterior p U n
  let μ := p.μ.map (Bridge.ends n)
  haveI : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map (Bridge.ends_m _).aemeasurable
  have eq : μ ⊗ₘ κ = p.μ.map (fun x => (Bridge.ends n x,R U n x)) :=
    compProd_map_condDistrib (R_m U n).aemeasurable
  calc
    _ = ∫ z, ∫ r, F (z,r) ∂κ z ∂μ := by
      simp_rw [rescale]
      exact integral_rnDeriv_smul (f:=fun z => ∫ r, F (z,r) ∂κ z) (ends_ac p n)
    _ = ∫ z, F z ∂μ ⊗ₘ κ :=
      (Measure.integral_compProd (Bridge.unit_int m b)).symm
    _ = _ := by
      rw [eq,integral_map ((Bridge.ends_m n).prodMk (R_m U n)).aemeasurable
        m.aestronglyMeasurable]

theorem integrate_test (p : Law A) (U : A → K) (n : ℕ)
    (φ : K → ℝ) (m : Measurable φ) (b : ∀ r, φ r ∈ Icc 0 1)
    (F : Bridge.Ends A → ℝ) (f : Measurable F) (c : ∀ z, F z ∈ Icc 0 1) :
    (∫ x, φ (R U n x) * F (Bridge.ends n x) ∂p.μ) =
      ∫ z, (∫ r, φ r ∂weighted p U n z) * F z ∂independent p := by
  have h := integrate_weighted p U n
    ((m.comp measurable_snd).mul (f.comp measurable_fst)) (fun z => by
      simp only [Function.comp_apply,abs_mul,abs_of_nonneg (b _).1,abs_of_nonneg (c _).1]
      exact mul_le_one₀ (b _).2 (c _).1 (c _).2)
  simpa only [Function.comp_apply,integral_mul_const] using h.symm
end CutOverlaps.History.Junction.Rotor
end

/-! The initial density has integral one on almost every row, without a pointwise bound. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [MeasurableSpace A] {p : Law A} {n : ℕ}

def jointWeight (p : Law A) (z : Bridge.Ends A) := (p.pair.rnDeriv (independent p) z).toReal

theorem joint_i (p : Law A) : Integrable (jointWeight p) (independent p) :=
  Measure.integrable_toReal_rnDeriv

theorem joint_m (p : Law A) : Measurable (jointWeight p) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

theorem joint_pair (p : Law A) (f : Bridge.Ends A → ℝ) :
    (∫ z, jointWeight p z * f z ∂independent p) = ∫ z, f z ∂p.pair :=
  integral_rnDeriv_smul (f:=f) p.domination

theorem joint_real (p : Law A) {S : Set (Bridge.Ends A)} (m : MeasurableSet S) :
    (∫ z in S, jointWeight p z ∂independent p) = p.pair.real S := by
  rw [←integral_indicator m]
  have e (z) : S.indicator (jointWeight p) z =
      jointWeight p z * S.indicator (fun _ => (1:ℝ)) z := by
    by_cases h : z ∈ S <;> simp [h]
  simp_rw [e]
  rw [joint_pair,integral_indicator m,setIntegral_const,smul_eq_mul,mul_one]

theorem mass_real (p : Law A) (n : ℕ) {S : Set (Bridge.Ends A)} (m : MeasurableSet S) :
    (∫ z in S, massFn p n z ∂independent p) = (p.μ.map (Bridge.ends n)).real S := by
  rw [←integral_indicator m]
  have e (z) : S.indicator (massFn p n) z =
      ((p.μ.map (Bridge.ends n)).rnDeriv (independent p) z).toReal •
        S.indicator (fun _ => (1:ℝ)) z := by
    by_cases h : z ∈ S <;> simp [h,massFn]
  simp_rw [e]
  rw [integral_rnDeriv_smul (ends_ac p n),integral_indicator m,setIntegral_const,
    smul_eq_mul,mul_one]

theorem rows (p : Law A) : ∀ᵐ u ∂p.pair.fst,
    (∫ v, jointWeight p (u,v) ∂p.pair.snd) = 1 := by
  have it : Integrable (jointWeight p) (p.pair.fst.prod p.pair.snd) := joint_i p
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (f:=fun u => ∫ v, jointWeight p (u,v) ∂p.pair.snd) (g:=fun _ => (1:ℝ))
    (fun _ _ _ => it.integral_prod_left.integrableOn) (fun _ _ _ => integrable_const _)
    (fun s hs _ => ?_)
  have e := setIntegral_prod (jointWeight p)
    (s:=s) (t:=univ) it.integrableOn
  simp only [setIntegral_univ] at e
  rw [←e,joint_real p (hs.prod MeasurableSet.univ),setIntegral_const,
    smul_eq_mul,mul_one,Measure.real,Measure.real,Measure.fst,Measure.map_apply measurable_fst hs]
  congr 2
  ext x
  simp
end CutOverlaps.History.Junction.Rotor
end

/-! The subgroup average has the same integral as the initial test on every saturated set. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [MeasurableSpace A] {p : Law A} {n : ℕ}

variable [Group K] [MetricSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] {U : A → K} {a : A} {ζ : Measure K}
    {ν : Measure (N U)} {φ : K → ℝ}

omit [MeasurableSpace A]
variable [CompactSpace K] [IsProbabilityMeasure ζ] [ζ.IsHaarMeasure] {T : Set K}

omit [IsProbabilityMeasure ζ] in
theorem shift_subset (m : Measurable φ) (t : MeasurableSet T)
    (s : Saturated U T) (v : N U) :
    (∫ g in T, φ (v.val * g⁻¹) ∂ζ) = ∫ g in T, φ g⁻¹ ∂ζ := by
  letI := right ζ
  have h := measurePreserving_mul_right ζ (v.val)⁻¹
  have pre : (fun g => g*v.val⁻¹) ⁻¹' T = T := by
    ext g
    exact s g _ ((N U).inv_mem v.property)
  have mm : Measurable (fun g : K => φ g⁻¹) := m.comp measurable_inv
  have e := setIntegral_map (μ:=ζ) t mm.aestronglyMeasurable h.measurable.aemeasurable
  rw [h.map_eq,pre] at e
  simpa only [mul_inv_rev,inv_inv] using e.symm

theorem saturated_integral [IsProbabilityMeasure ν] (m : Measurable φ)
    (b : ∀ g, |φ g| ≤ 1) (t : MeasurableSet T) (s : Saturated U T) :
    (∫ g in T, initial U ν φ g ∂ζ) = ∫ g in T, φ g⁻¹ ∂ζ := by
  let F : K → N U → ℝ := fun g v => φ (v.val * g⁻¹)
  have fm : Measurable (Function.uncurry F) :=
    m.comp ((measurable_subtype_coe.comp measurable_snd).mul measurable_fst.inv)
  have fi : Integrable (Function.uncurry F) ((ζ.restrict T).prod ν) :=
    Bridge.unit_int fm (fun _ => b _)
  change (∫ g in T, ∫ v, F g v ∂ν ∂ζ) = _
  rw [integral_integral_swap fi]
  unfold F
  simp_rw [shift_subset (ζ:=ζ) m t s]
  simp
end CutOverlaps.History.Junction.Rotor
end

/-! Integrability and joint measurability in the two ends and the Haar coordinate. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [MeasurableSpace A] {p : Law A} {n : ℕ}

variable [Group K] [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {U : A → K} {a : A} {ζ : Measure K}

def reply (p : Law A) (U : A → K) (φ : K → ℝ) (n : ℕ) (z : Bridge.Ends A × K) :=
  ∫ r, φ (r * z.2⁻¹) ∂weighted p U n z.1

def original (p : Law A) (φ : K → ℝ) (z : Bridge.Ends A × K) :=
  jointWeight p z.1 * φ z.2⁻¹

variable {φ : K → ℝ}

theorem reply_b (b : ∀ g, |φ g| ≤ 1) (z : Bridge.Ends A × K) :
    |reply p U φ n z| ≤ massFn p n z.1 := by
  simpa only [reply,one_mul,weighted_mass] using
    (bounded_integral (μ:=weighted p U n z.1) (fun r => b (r*z.2⁻¹)))

theorem reply_const (p : Law A) (U : A → K) (n : ℕ) (z : Bridge.Ends A × K) :
    reply p U (fun _ => 1) n z = massFn p n z.1 := by
  rw [reply,integral_const,weighted_mass,smul_eq_mul,mul_one]

variable [IsTopologicalGroup K]

theorem reply_m (m : Measurable φ) : Measurable (reply p U φ n) := by
  let κ : Kernel (Bridge.Ends A × K) K := (posterior p U n).comap
    (Prod.fst : Bridge.Ends A × K → Bridge.Ends A) measurable_fst
  have h : Measurable fun z : (Bridge.Ends A × K) × K => φ (z.2 * z.1.2⁻¹) :=
    m.comp (measurable_snd.mul (measurable_snd.comp measurable_fst).inv)
  have j : Measurable fun z : Bridge.Ends A × K => ∫ r, φ (r * z.2⁻¹) ∂κ z :=
    (StronglyMeasurable.integral_kernel_prod_right (κ:=κ)
      (f:=fun z r => φ (r * z.2⁻¹)) h.stronglyMeasurable).measurable
  unfold reply
  simp_rw [rescale]
  exact ((mass_m p n).comp measurable_fst).mul j

theorem reply_i [IsProbabilityMeasure ζ] (m : Measurable φ) (b : ∀ g, |φ g| ≤ 1) :
    Integrable (reply p U φ n) ((independent p).prod ζ) :=
  ((mass_i p n).comp_fst ζ).mono' (reply_m m).aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact reply_b b z)

omit [CompactSpace K]

theorem original_m (m : Measurable φ) : Measurable (original p φ) :=
  ((joint_m p).comp measurable_fst).mul (m.comp measurable_snd.inv)

theorem original_i [IsProbabilityMeasure ζ] (m : Measurable φ) (b : ∀ g, |φ g| ≤ 1) :
    Integrable (original p φ) ((independent p).prod ζ) := by
  refine ((joint_i p).comp_fst ζ).mono' (original_m m).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  have nn : 0 ≤ jointWeight p z.1 := ENNReal.toReal_nonneg
  rw [Real.norm_eq_abs,original,abs_mul,abs_of_nonneg nn]
  exact mul_le_of_le_one_right nn (b _)
end CutOverlaps.History.Junction.Rotor
end

/-! Changing from the independent halves to the true law with the initial density. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [MeasurableSpace A] {p : Law A} {n : ℕ}

theorem times_unit {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (h : Integrable f μ) (m : Measurable g) (b : ∀ x, |g x| ≤ 1) :
    Integrable (fun x => f x * g x) μ := by
  refine h.norm.mono' (h.aestronglyMeasurable.mul m.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (b _)

theorem under_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ξ : Measure Y} {T : X → Y} {f : Y → ℝ}
    (h : MeasurePreserving T μ ξ) (m : Measurable f) :
    (∫ x, f (T x) ∂μ) = ∫ y, f y ∂ξ := by
  rw [←h.map_eq,integral_map h.measurable.aemeasurable m.aestronglyMeasurable]

variable [MeasurableSingletonClass A] [Countable A]
    [Group K] [MetricSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {U : A → K} {a : A} {ζ : Measure K}
    {ν : Measure (N U)}
variable {φ : K → ℝ} {F : Bridge.Ends A × K → ℝ}

variable [IsProbabilityMeasure ζ]

theorem input_pair (m : Measurable φ) (b : ∀ r, |φ r| ≤ 1)
    (mf : Measurable F) (bf : ∀ z, |F z| ≤ 1) :
    (∫ z, original p φ z * F (seen U n z) ∂(independent p).prod ζ) =
      ∫ g, ∫ x, φ g⁻¹ * F (Bridge.ends n x,g * R U n x) ∂p.μ ∂ζ := by
  have i : Integrable (fun z => original p φ z * F (seen U n z))
      ((independent p).prod ζ) :=
    times_unit (original_i m b) (mf.comp (seen_m U n)) fun _ => bf _
  rw [integral_prod_symm _ i]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  let f : Bridge.Ends A → ℝ := fun z => φ g⁻¹ * F (seen U n (z,g))
  have mm : Measurable f := measurable_const.mul (mf.comp
    ((seen_m U n).comp (measurable_id.prodMk measurable_const)))
  calc
    _ = ∫ z, jointWeight p z * f z ∂independent p := by simp only [original,mul_assoc,f]
    _ = ∫ z, f z ∂p.pair := joint_pair p f
    _ = _ := by
      rw [Law.pair,integral_map (CommonStates.Process.m_cut _).aemeasurable
        mm.aestronglyMeasurable]
      simp only [f,seen_cut]
end CutOverlaps.History.Junction.Rotor
end

/-! Pairing against an arbitrary bounded test of the new observation. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [MeasurableSpace A] {p : Law A} {n : ℕ}

variable [MeasurableSingletonClass A] [Countable A]
    [Group K] [MetricSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {U : A → K} {a : A} {ζ : Measure K}
    {ν : Measure (N U)}
variable {φ : K → ℝ} {F : Bridge.Ends A × K → ℝ}

variable [IsProbabilityMeasure ζ]

theorem output_pair (m : Measurable φ) (b : ∀ r, |φ r| ≤ 1)
    (mf : Measurable F) (bf : ∀ z, |F z| ≤ 1) :
    (∫ z, reply p U φ n z * F z ∂(independent p).prod ζ) =
      ∫ g, ∫ x, φ (R U n x * g⁻¹) * F (Bridge.ends n x,g) ∂p.μ ∂ζ := by
  have i : Integrable (fun z => reply p U φ n z * F z)
      ((independent p).prod ζ) := times_unit (reply_i m b) mf bf
  rw [integral_prod_symm _ i]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  let T : Bridge.Ends A × K → ℝ := fun z => φ (z.2*g⁻¹) * F (z.1,g)
  have tm : Measurable T :=
    (m.comp (measurable_snd.mul measurable_const)).mul
      (mf.comp (measurable_fst.prodMk measurable_const))
  have tb (z) : |T z| ≤ 1 := by
    unfold T
    rw [abs_mul]
    exact mul_le_one₀ (b _) (abs_nonneg _) (bf _)
  simpa only [T,reply,integral_mul_const] using integrate_weighted p U n tm tb

theorem swap_pair [ζ.IsHaarMeasure] (m : Measurable φ) (b : ∀ r, |φ r| ≤ 1)
    (mf : Measurable F) (bf : ∀ z, |F z| ≤ 1) :
    (∫ g, ∫ x, φ g⁻¹ * F (Bridge.ends n x,g * R U n x) ∂p.μ ∂ζ) =
      ∫ g, ∫ x, φ (R U n x * g⁻¹) * F (Bridge.ends n x,g) ∂p.μ ∂ζ := by
  letI := right ζ
  let f : Path A × K → ℝ := fun z =>
    φ z.2⁻¹ * F (Bridge.ends n z.1,z.2 * R U n z.1)
  let t : Path A × K → ℝ := fun z =>
    φ (R U n z.1 * z.2⁻¹) * F (Bridge.ends n z.1,z.2)
  have fm : Measurable f := by unfold f; have mr := R_m U n; have me := Bridge.ends_m (A:=A) n; fun_prop
  have tm : Measurable t := by unfold t; have mr := R_m U n; have me := Bridge.ends_m (A:=A) n; fun_prop
  have fi : Integrable f (p.μ.prod ζ) := Bridge.unit_int fm fun z => by
    unfold f
    rw [abs_mul]
    exact mul_le_one₀ (b _) (abs_nonneg _) (bf _)
  have ti : Integrable t (p.μ.prod ζ) := Bridge.unit_int tm fun z => by
    unfold t
    rw [abs_mul]
    exact mul_le_one₀ (b _) (abs_nonneg _) (bf _)
  change (∫ g, ∫ x, f (x,g) ∂p.μ ∂ζ) = ∫ g, ∫ x, t (x,g) ∂p.μ ∂ζ
  rw [←integral_prod_symm f fi,←integral_prod_symm t ti,integral_prod f fi,integral_prod t ti]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h := under_map (measurePreserving_mul_right ζ (R U n x))
    (show Measurable fun g => t (x,g) from tm.comp (measurable_const.prodMk measurable_id))
  refine Eq.trans ?_ h
  simp only [f,t,mul_inv_rev,mul_inv_cancel_left]
end CutOverlaps.History.Junction.Rotor
end

/-! Fixing the independent past turns every two-ends tail event into a skew future tail event. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [MeasurableSpace A] {p : Law A} {n : ℕ}

variable [Group K] [MeasurableSpace K]

def inject (u : Stream A) (z : Path A × K) : Bridge.Ends A × K :=
  ((u,future z.1),z.2)

def insertPast (u : Stream A) (z : Stream A × K) : Bridge.Ends A × K :=
  ((u,z.1),z.2)

omit [Group K] in
theorem inject_m (u : Stream A) : Measurable (inject (K:=K) u) :=
  (measurable_const.prodMk (future_m.comp measurable_fst)).prodMk measurable_snd

omit [Group K] in
theorem insert_m (u : Stream A) : Measurable (insertPast (K:=K) u) :=
  (measurable_const.prodMk measurable_fst).prodMk measurable_snd

omit [MeasurableSpace A] [MeasurableSpace K] in
theorem inject_view (U : A → K) (n : ℕ) (u : Stream A) (z : Path A × K) :
    seen U n (inject u z) = insertPast u (view U n z) := by
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · have e := congrArg Prod.snd (drop_cut z.1 n)
    exact e
  exact congrArg (z.2 * ·) (travel_future U n z.1)

variable {U : A → K} {ζ : Measure K}

theorem section_tail {B : Set (Bridge.Ends A × K)} (b : ∀ n, Visible (seen U n) B)
    (u : Stream A) : Tail p ζ U (inject u ⁻¹' B) := by
  intro n
  obtain ⟨S,m,e⟩ := b n
  refine ⟨_,insert_m u m,ae_of_all _ fun z => propext ?_⟩
  rw [←e]
  change seen U n (inject u z) ∈ S ↔ insertPast u (view U n z) ∈ S
  rw [inject_view]

omit [Group K] in
theorem slice_integral [IsProbabilityMeasure ζ] {w : Bridge.Ends A × K → ℝ}
    (m : Measurable w) (i : Integrable w ((independent p).prod ζ)) :
    (∫ z, w z ∂(independent p).prod ζ) =
      ∫ u, ∫ z, w (inject u z) ∂p.μ.prod ζ ∂p.pair.fst := by
  let T : Stream A × (Path A × K) → Bridge.Ends A × K := fun z => inject z.1 z.2
  have mp : MeasurePreserving T (p.pair.fst.prod (p.μ.prod ζ)) ((independent p).prod ζ) :=
    (measurePreserving_prodAssoc p.pair.fst p.pair.snd ζ).symm.comp
      ((MeasurePreserving.id p.pair.fst).prod ((future_mp p).prod (MeasurePreserving.id ζ)))
  rw [←under_map mp m]
  exact integral_prod (fun z => w (T z)) (mp.integrable_comp_of_integrable i)

end CutOverlaps.History.Junction.Rotor
end

/-! The reverse martingale identity for every observation and every measurable set. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [MeasurableSpace A] {p : Law A} {n : ℕ}

variable [MeasurableSingletonClass A] [Countable A]
    [Group K] [MetricSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {U : A → K} {a : A} {ζ : Measure K}
    {ν : Measure (N U)}
variable {φ : K → ℝ} {F : Bridge.Ends A × K → ℝ}

variable [IsProbabilityMeasure ζ] [ζ.IsHaarMeasure]

theorem pair_test (m : Measurable φ) (b : ∀ r, |φ r| ≤ 1)
    (mf : Measurable F) (bf : ∀ z, |F z| ≤ 1) :
    (∫ z, original p φ z * F (seen U n z) ∂(independent p).prod ζ) =
      ∫ z, reply p U φ n (seen U n z) * F (seen U n z) ∂(independent p).prod ζ := by
  rw [under_map (seen_mp U p ζ n)
    (show Measurable (fun z => reply p U φ n z * F z) from (reply_m m).mul mf),
    input_pair m b mf bf,output_pair m b mf bf]
  exact swap_pair m b mf bf

theorem pair_set (m : Measurable φ) (b : ∀ r, |φ r| ≤ 1)
    {S : Set (Bridge.Ends A × K)} (h : MeasurableSet S) :
    (∫ z in seen U n ⁻¹' S, original p φ z ∂(independent p).prod ζ) =
      ∫ z in seen U n ⁻¹' S, reply p U φ n (seen U n z) ∂(independent p).prod ζ := by
  let f := S.indicator fun _ => (1:ℝ)
  have mf : Measurable f := measurable_const.indicator h
  have bf : ∀ z, |f z| ≤ 1 := fun z => by by_cases e : z ∈ S <;> simp [f,e]
  have e (w : Bridge.Ends A × K → ℝ) :
      (seen U n ⁻¹' S).indicator w = fun z => w z * f (seen U n z) := by
    funext z
    by_cases j : seen U n z ∈ S <;> simp [j,f]
  rw [←integral_indicator (seen_m U n h),←integral_indicator (seen_m U n h),e,e]
  exact pair_test m b mf bf
end CutOverlaps.History.Junction.Rotor
end

/-! Computing the tail integral one past at a time, without selecting saturated representatives measurably. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [MeasurableSpace A] {p : Law A} {n : ℕ}

theorem slice_set [MeasurableSpace K] {ζ : Measure K} [IsProbabilityMeasure ζ]
    {B : Set (Bridge.Ends A × K)} {w : Bridge.Ends A × K → ℝ}
    (h : MeasurableSet B) (m : Measurable w) (i : Integrable w ((independent p).prod ζ)) :
    (∫ z in B, w z ∂(independent p).prod ζ) =
      ∫ u, ∫ z in inject u ⁻¹' B, w (inject u z) ∂p.μ.prod ζ ∂p.pair.fst := by
  rw [←integral_indicator h,slice_integral (m.indicator h) (i.indicator h)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [←integral_indicator (inject_m u h)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases l : inject u z ∈ B <;> simp [l]

variable [MeasurableSingletonClass A] [Countable A]
    [Group K] [MetricSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {U : A → K} {a : A} {ζ : Measure K}
    {ν : Measure (N U)}
variable {φ : K → ℝ} {F : Bridge.Ends A × K → ℝ}

variable [IsProbabilityMeasure ζ] [ζ.IsHaarMeasure] [IsProbabilityMeasure ν]

theorem orthogonal (tr : CommonStates.Readout.Trivial p.pair)
    (pos : Bridge.AllLetters p) (gen : Dense (Subgroup.closure (range U) : Set K))
    (m : Measurable φ) (b : ∀ r, |φ r| ≤ 1)
    {B : Set (Bridge.Ends A × K)} (h : ∀ n, Visible (seen U n) B) :
    (∫ z in B, original p φ z ∂(independent p).prod ζ) =
      ∫ z in B, initial U ν φ z.2 ∂(independent p).prod ζ := by
  have mb := (h 0).measurable (seen_m U 0)
  have mi : Measurable fun z : Bridge.Ends A × K => initial U ν φ z.2 :=
    (initial_m m).comp measurable_snd
  rw [slice_set mb (original_m m) (original_i m b),
    slice_set mb mi (Bridge.unit_int mi (fun _ => initial_b b _))]
  refine integral_congr_ae ?_
  filter_upwards [rows p] with u hu
  obtain ⟨T,tm,s,e⟩ := (tail U p ζ tr pos gen _).mp (section_tail h u)
  have e' : Prod.snd ⁻¹' T = (univ : Set (Path A)) ×ˢ T := by ext; simp
  rw [setIntegral_congr_set e,setIntegral_congr_set e,e']
  let f : Path A → ℝ := fun x => jointWeight p (u,future x)
  have one : (∫ x, f x ∂p.μ) = 1 := by
    refine Eq.trans ?_ hu
    exact under_map (future_mp p)
      (show Measurable (fun v => jointWeight p (u,v)) from
        (joint_m p).comp (measurable_const.prodMk measurable_id))
  change (∫ z in univ ×ˢ T, f z.1 * φ z.2⁻¹ ∂p.μ.prod ζ) =
    ∫ z in univ ×ˢ T, initial U ν φ z.2 ∂p.μ.prod ζ
  rw [setIntegral_prod_mul f (fun g => φ g⁻¹),setIntegral_univ,one,one_mul,
    ←Measure.prod_restrict,Measure.restrict_univ,integral_fun_snd,probReal_univ,one_smul]
  exact (saturated_integral m b tm s).symm
end CutOverlaps.History.Junction.Rotor
end

/-! Scalar almost sure convergence along the actual moving sequence of observations. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [MeasurableSpace A] {p : Law A} {n : ℕ}

variable [MeasurableSingletonClass A] [Countable A]
    [Group K] [MetricSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {U : A → K} {a : A} {ζ : Measure K}
    {ν : Measure (N U)}
variable {φ : K → ℝ} {F : Bridge.Ends A × K → ℝ}

variable [IsProbabilityMeasure ζ] [ζ.IsHaarMeasure] [IsProbabilityMeasure ν] [ν.IsHaarMeasure]

def contrast (p : Law A) (U : A → K) (a : A) (ν : Measure (N U)) (φ : K → ℝ)
    (n : ℕ) (z : Bridge.Ends A × K) :=
  reply p U φ n z - phaseMean U a ν φ n z.2

theorem scalar_limit (a : A) (tr : CommonStates.Readout.Trivial p.pair)
    (pos : Bridge.AllLetters p) (gen : Dense (Subgroup.closure (range U) : Set K))
    (m : Measurable φ) (b : ∀ r, |φ r| ≤ 1) :
    ∀ᵐ z ∂(independent p).prod ζ,
      Tendsto (fun n => contrast p U a ν φ n (seen U n z)) atTop (𝓝 0) := by
  let μ := (independent p).prod ζ
  let L := fun z : Bridge.Ends A × K => initial U ν φ z.2
  have lm : Measurable L := (initial_m m).comp measurable_snd
  have li : Integrable L μ := Bridge.unit_int lm (fun _ => initial_b b _)
  have oi : Integrable (original p φ) μ := original_i m b
  have ri (n : ℕ) : Integrable (fun z => reply p U φ n (seen U n z)) μ :=
    (seen_mp U p ζ n).integrable_comp_of_integrable (reply_i m b)
  have e (n : ℕ) (z) :
      contrast p U a ν φ n (seen U n z) = reply p U φ n (seen U n z) - L z := by
    unfold contrast L
    exact congrArg (reply p U φ n (seen U n z) - ·) (phase_shift a m n z.1.2 z.2)
  refine Reverse.tendsto (g:=fun z => original p φ z - L z)
    ⟨seen_decreasing U,oi.sub li,?_,?_,?_,?_⟩
  · intro n
    exact (reply_m m).sub ((phaseMean_m m).comp measurable_snd)
  · intro n
    simp_rw [e]
    exact (ri n).sub li
  · intro n S h
    simp_rw [e]
    rw [integral_sub oi.integrableOn li.integrableOn,
      integral_sub (ri n).integrableOn li.integrableOn,pair_set m b h]
  · intro B h
    rw [integral_sub oi.integrableOn li.integrableOn,sub_eq_zero]
    exact orthogonal tr pos gen m b h
end CutOverlaps.History.Junction.Rotor
end
