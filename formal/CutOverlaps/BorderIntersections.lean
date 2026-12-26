import CutOverlaps.BorderOrderBounds
import CutOverlaps.JunctionStates

/-! Average intersection on the original half-lines. Positivity refers to the cut density itself, with no topological closure. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Cost.Sharp.Intersection

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m k : ℕ} {u : Word A n} {x y z : Path A}

def support (p : Law A) (y : Stream A) :=
  {x : Stream A | 0 < Touch.h p (sew (x,y))}

def level (p : Law A) (s : ℕ) := {y : Stream A | p.right y = s}

def futureLaw (p : Law A) (s : ℕ) := ProbabilityTheory.cond p.pair.snd (level p s)

def w (p : Law A) (s j : ℕ) :=
  ∫ ys : Fin j → Stream A, p.pair.fst.real {x | ∀ i, x ∈ support p (ys i)}
    ∂Measure.pi (fun _ : Fin j => futureLaw p s)

def likelihood (p : Law A) (s : ℕ) (x : Stream A) :=
  (futureLaw p s).real {y | x ∈ support p y}

def core (p : Law A) (s : ℕ) := {x | likelihood p s x = 1}

def PairwiseOverlap (p : Law A) :=
  ∃ U : Set (Stream A), (∀ᵐ y ∂p.pair.snd, y ∈ U) ∧
    ∀ y ∈ U, ∀ z ∈ U, p.right y = p.right z →
      0 < p.pair.fst (support p y ∩ support p z)

def Positive (p : Law A) (s : ℕ) := ∃ c : ℝ, 0 < c ∧ Tendsto (w p s) atTop (𝓝 c)

theorem past_map (p : Law A) : MeasurePreserving past p.μ p.pair.fst := by
  refine ⟨past_m,?_⟩
  rw [Law.pair,Measure.fst,Measure.map_map measurable_fst (CommonStates.Process.m_cut _)]
  rfl

theorem future_map (p : Law A) : MeasurePreserving Junction.future p.μ p.pair.snd := by
  refine ⟨future_m,?_⟩
  rw [Law.pair,Measure.snd,Measure.map_map measurable_snd (CommonStates.Process.m_cut _)]
  rfl

theorem level_m (p : Law A) (s : ℕ) : MeasurableSet (level p s) :=
  measurableSet_eq_fun p.right_m measurable_const

theorem level_eq (p : Law A) (s : ℕ) :
    (Junction.future ⁻¹' level p s) =ᶠ[ae p.μ] p.cell s := by
  filter_upwards [p.agree] with x hx
  exact propext (show p.right (Junction.future x) = s ↔ p.state x = s by rw [hx])

theorem level_mass (p : Law A) (s : ℕ) : p.pair.snd (level p s) = p.μ (p.cell s) := by
  rw [←(future_map p).measure_preimage (level_m p s).nullMeasurableSet]
  exact measure_congr (level_eq p s)

theorem probability (h : s ∈ p.active) : IsProbabilityMeasure (futureLaw p s) :=
  ProbabilityTheory.cond_isProbabilityMeasure ((level_mass p s).trans_ne h)

theorem conditional (p : Law A) (s : ℕ) :
    MeasurePreserving Junction.future (p.atState s) (futureLaw p s) := by
  refine ⟨future_m,?_⟩
  rw [Law.atState,futureLaw,ProbabilityTheory.cond,ProbabilityTheory.cond,
    Measure.map_smul,level_mass,←Measure.restrict_congr_set (level_eq p s),
    ←Measure.restrict_map future_m (level_m p s),(future_map p).map_eq]

theorem support_m (p : Law A) :
    MeasurableSet {z : Stream A × Stream A | z.1 ∈ support p z.2} :=
  measurableSet_lt measurable_const ((p.μ.measurable_rnDeriv _).ennreal_toReal.comp sew_m)

end CutOverlaps.History.Junction.Cost.Sharp.Intersection
end

/-! Simultaneous path identities at a common past. Any almost sure predicate may be prescribed on the two splices. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Cost.Sharp.Intersection

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m k : ℕ} {u : Word A n} {x y z : Path A}

omit [MeasurableSpace A] in
theorem splice_past (x y : Path A) : past (splice 0 (x,y)) = past x := by
  rw [←sew_of]
  simpa only using congrArg Prod.fst (cut_sew (past x,Junction.future y))

omit [MeasurableSpace A] in
theorem splice_future (x y : Path A) : Junction.future (splice 0 (x,y)) =
    Junction.future y := by
  rw [←sew_of]
  simpa only using congrArg Prod.snd (cut_sew (past x,Junction.future y))

theorem past_support_m (p : Law A) (v : Stream A) : MeasurableSet (support p v) :=
  (show Measurable (fun x : Stream A => (x,v)) from measurable_prodMk_right) (support_m p)

theorem common_past (a : PairwiseOverlap p) {Q : Path A → Prop} (h : ∀ᵐ y ∂p.μ, Q y) :
    ∃ F : Set (Path A), (∀ᵐ y ∂p.μ, y ∈ F) ∧
      ∀ y ∈ F, ∀ z ∈ F, p.state y = p.state z →
        ∃ x, Q (splice 0 (x,y)) ∧ Q (splice 0 (x,z)) := by
  obtain ⟨U,hu,both⟩ := a
  let F := {y : Path A | Junction.future y ∈ U ∧ p.state y = p.right (Junction.future y) ∧
    ∀ᵐ x ∂p.μ, 0 < Touch.h p (splice 0 (x,y)) → Q (splice 0 (x,y))}
  refine ⟨F,((future_map p).quasiMeasurePreserving.ae hu).and
    (p.agree.and (left_to_right h)),?_⟩
  rintro y ⟨hy,ey,qy⟩ z ⟨hz,ez,qz⟩ same
  have m := (past_support_m p (Junction.future y)).inter
    (past_support_m p (Junction.future z))
  have b := both _ hy _ hz (ey.symm.trans (same.trans ez))
  rw [←(past_map p).measure_preimage m.nullMeasurableSet] at b
  obtain ⟨x,hx,ay,az⟩ := hit b.ne' (qy.and qz)
  refine ⟨x,ay ?_,az ?_⟩
  · rw [←sew_of]
    exact hx.1
  rw [←sew_of]
  exact hx.2

end CutOverlaps.History.Junction.Cost.Sharp.Intersection
end

/-! Fubini for the average common positive set. Each future coordinate is an independent sample of the conditional future measure. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Cost.Sharp.Intersection

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m k : ℕ} {u : Word A n} {x y z : Path A}

def commonSpace (p : Law A) (j : ℕ) :=
  {z : Stream A × (Fin j → Stream A) | ∀ i, z.1 ∈ support p (z.2 i)}

theorem common_m (p : Law A) (j : ℕ) : MeasurableSet (commonSpace p j) := by
  rw [commonSpace,setOf_forall]
  apply MeasurableSet.iInter
  intro i
  have m : Measurable (fun z : Stream A × (Fin j → Stream A) => (z.1,z.2 i)) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  exact m (support_m p)

theorem likelihood_m (h : s ∈ p.active) : Measurable (likelihood p s) := by
  letI := probability h
  exact (measurable_measure_prodMk_left (ν := futureLaw p s) (support_m p)).ennreal_toReal

theorem core_m (h : s ∈ p.active) : MeasurableSet (core p s) :=
  measurableSet_eq_fun (likelihood_m h) measurable_const

theorem average (h : s ∈ p.active) (j : ℕ) :
    w p s j = (p.pair.fst.prod (Measure.pi (fun _ : Fin j => futureLaw p s))).real
      (commonSpace p j) := by
  letI := probability h
  rw [measureReal_def,Measure.prod_apply_symm (common_m p j)]
  exact integral_toReal (measurable_measure_prodMk_right (common_m p j)).aemeasurable
    (ae_of_all _ (fun _ => measure_lt_top _ _))

theorem product (h : s ∈ p.active) (j : ℕ) (x : Stream A) :
    (Measure.pi (fun _ : Fin j => futureLaw p s)).real (Prod.mk x ⁻¹' commonSpace p j) =
      (likelihood p s x)^j := by
  letI := probability h
  have e : Prod.mk x ⁻¹' commonSpace p j = Set.univ.pi
      (fun _ : Fin j => {y | x ∈ support p y}) := by
    ext z
    simp [commonSpace]
  rw [measureReal_def,e,Measure.pi_pi]
  simp only [likelihood,measureReal_def,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ENNReal.toReal_pow]

theorem powers (h : s ∈ p.active) (j : ℕ) :
    w p s j = ∫ x, (likelihood p s x)^j ∂p.pair.fst := by
  letI := probability h
  rw [average h,measureReal_def,Measure.prod_apply (common_m p j)]
  simp_rw [←product h j]
  exact (integral_toReal (measurable_measure_prodMk_left (common_m p j)).aemeasurable
    (ae_of_all _ (fun _ => measure_lt_top _ _))).symm

end CutOverlaps.History.Junction.Cost.Sharp.Intersection
end

/-! Pairwise overlap forces the terminal state to be determined by the initial state and the intervening word. Arbitrary values on impossible inputs are filled in only to facilitate finite counting. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Cost.Sharp.Intersection

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m k : ℕ} {u : Word A n} {x y z : Path A}

def agreed (p : Law A) (x : Path A) :=
  ∀ n : ℕ, p.state (shift n x) = p.right (Junction.future (shift n x))

theorem agreed_ae (p : Law A) : ∀ᵐ x ∂p.μ, agreed p x :=
  ae_all_iff.mpr (fun i => (p.moves i).quasiMeasurePreserving.ae p.agree)

omit [MeasurableSpace A] in
theorem later_future (x y : Path A) (n : ℕ) :
    Junction.future (shift n (splice 0 (x,y))) = Junction.future (shift n y) := by
  funext i
  simp [shift,splice,show ¬ (i:ℤ)+n < 0 by omega]

omit [MeasurableSpace A] in
theorem later_past (x : Path A) (e : block 0 n y = block 0 n z) :
    past (shift n (splice 0 (x,y))) = past (shift n (splice 0 (x,z))) := by
  funext i
  change splice 0 (x,y) (-(i:ℤ)-1+n) = splice 0 (x,z) (-(i:ℤ)-1+n)
  rw [splice,splice]
  split
  · rfl
  have a := congrFun e (⟨n-i-1,by omega⟩ : Fin n)
  simp only [block,Nat.cast_zero,zero_add] at a
  rw [show -(i:ℤ)-1+n = ((n-i-1:ℕ):ℤ) by omega]
  exact a

theorem agree_transition (h : PairwiseOverlap p) :
    ∃ F : Set (Path A), (∀ᵐ y ∂p.μ, y ∈ F) ∧
      ∀ y ∈ F, ∀ z ∈ F, p.state y = p.state z →
        ∀ n : ℕ, block 0 n y = block 0 n z → p.state (shift n y) = p.state (shift n z) := by
  obtain ⟨U,a,q⟩ := common_past h (agreed_ae p)
  refine ⟨{y | y ∈ U ∧ agreed p y},a.and (agreed_ae p),?_⟩
  rintro y ⟨m,hy⟩ z ⟨l,hz⟩ state n e
  obtain ⟨x,ax,bx⟩ := q y m z l state
  have pxy := ax n
  have pxz := bx n
  rw [later_future] at pxy pxz
  rw [hy n,hz n,←pxy,←pxz]
  exact congrArg p.left (later_past x e)

structure Transition (p : Law A) where
  next : ∀ n, Word A n → ℕ → ℕ
  valid : ∀ n u s, next n u s ∈ p.active
  ae : ∀ᵐ y ∂p.μ, ∀ n : ℕ, next n (block 0 n y) (p.state y) = p.state (shift n y)

theorem deterministic (h : PairwiseOverlap p) : Nonempty (Transition p) := by
  obtain ⟨F,a,k⟩ := agree_transition h
  obtain ⟨x,hx⟩ := p.active_ae.exists
  let G := {y | y ∈ F ∧ ∀ n : ℕ, p.state (shift n y) ∈ p.active}
  have g : ∀ᵐ y ∂p.μ, y ∈ G := a.and (ae_all_iff.mpr
    (fun n => (p.moves n).quasiMeasurePreserving.ae p.active_ae))
  let T := fun (n : ℕ) (u : Word A n) (s : ℕ) =>
    ∃ y ∈ G, block 0 n y = u ∧ p.state y = s
  let r := fun (n : ℕ) (u : Word A n) (s : ℕ) =>
    if e : T n u s then p.state (shift n e.choose) else p.state x
  refine ⟨⟨r,?_,?_⟩⟩
  · intro n u s
    unfold r
    split
    · rename_i e
      exact e.choose_spec.1.2 n
    exact hx
  filter_upwards [g] with y hy n
  have e : T n (block 0 n y) (p.state y) := ⟨y,hy,rfl,rfl⟩
  rw [show r n _ _ = _ from dif_pos e]
  obtain ⟨m,l,same⟩ := e.choose_spec
  exact k _ m.1 _ hy.1 same n l

end CutOverlaps.History.Junction.Cost.Sharp.Intersection
end

/-! The powers decrease pointwise to the indicator of the pasts admitted by almost every future having the specified state. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Cost.Sharp.Intersection

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m k : ℕ} {u : Word A n} {x y z : Path A}

theorem core_iff (h : s ∈ p.active) (x : Stream A) :
    x ∈ core p s ↔ ∀ᵐ y ∂futureLaw p s, x ∈ support p y := by
  letI := probability h
  have m : MeasurableSet {y : Stream A | x ∈ support p y} :=
    (show Measurable (Prod.mk x : Stream A → _) from measurable_prodMk_left) (support_m p)
  change (futureLaw p s {y | x ∈ support p y}).toReal = 1 ↔ _
  rw [ENNReal.toReal_eq_one_iff,ae_iff_prob_eq_one (measurableSet_setOf.mp m)]

theorem core_path (h : s ∈ p.active) (x : Path A) (hx : past x ∈ core p s) :
    ∀ᵐ y ∂p.μ, p.state y = s → 0 < Touch.h p (splice 0 (x,y)) := by
  rw [←p.at_iff]
  filter_upwards [(conditional p s).quasiMeasurePreserving.ae ((core_iff h _).mp hx)]
    with y hy
  rw [←sew_of]
  exact hy

theorem limit (h : s ∈ p.active) :
    Tendsto (w p s) atTop (𝓝 (p.pair.fst.real (core p s))) := by
  letI := probability h
  let f : Stream A → ℝ := (core p s).indicator (fun _ => 1)
  have l : Tendsto (fun j : ℕ => ∫ x, (likelihood p s x)^j ∂p.pair.fst)
      atTop (𝓝 (∫ x, f x ∂p.pair.fst)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · exact fun j => ((likelihood_m h).pow_const j).aestronglyMeasurable
    · exact integrable_const _
    · intro j
      refine ae_of_all _ fun x => ?_
      have nn : 0 ≤ likelihood p s x := measureReal_nonneg
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg nn _)]
      exact pow_le_one₀ nn measureReal_le_one
    refine ae_of_all _ fun x => ?_
    by_cases e : x ∈ core p s
    · have eq : likelihood p s x = 1 := e
      simp only [f,indicator_of_mem e,eq,one_pow]
      exact tendsto_const_nhds
    rw [show f x = 0 from indicator_of_notMem e _]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one measureReal_nonneg
      (lt_of_le_of_ne measureReal_le_one e)
  have e : ∫ x, f x ∂p.pair.fst = p.pair.fst.real (core p s) := by
    unfold f
    rw [integral_indicator (core_m h),setIntegral_const,smul_eq_mul,mul_one]
  rw [e] at l
  exact l.congr (fun j => (powers h j).symm)

theorem positive_iff (h : s ∈ p.active) : Positive p s ↔ p.pair.fst (core p s) ≠ 0 := by
  constructor
  · rintro ⟨c,pos,q⟩
    rw [tendsto_nhds_unique q (limit h)] at pos
    exact (ENNReal.toReal_pos_iff.mp pos).1.ne'
  exact fun v => ⟨_,ENNReal.toReal_pos v (measure_ne_top _ _),limit h⟩

end CutOverlaps.History.Junction.Cost.Sharp.Intersection
end

/-! A minimal terminal support remains large after any extension. Thus every word occurs with each possible initial state drawn from that support. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Cost.Sharp.Intersection

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m k : ℕ} {u : Word A n} {x y z : Path A}

def terminals (p : Law A) {n : ℕ} (u : Word A n) :=
  {t | p.μ {x | block 0 n x = u ∧ p.state (shift n x) = t} ≠ 0}

def feasible (p : Law A) (s : ℕ) {n : ℕ} (u : Word A n) :=
  p.μ {x | p.state x = s ∧ block 0 n x = u} ≠ 0

theorem terminal_ae (p : Law A) (u : Word A n) :
    ∀ᵐ x ∂p.μ, block 0 n x = u → p.state (shift n x) ∈ terminals p u := by
  have r : ∀ᵐ x ∂p.μ, ∀ t ∉ terminals p u,
      ¬(block 0 n x = u ∧ p.state (shift n x) = t) := by
    apply ae_all_iff.mpr
    intro t
    by_cases ht : t ∈ terminals p u
    · exact ae_of_all _ fun _ ne => (ne ht).elim
    have z : p.μ {x | block 0 n x = u ∧ p.state (shift n x) = t} = 0 := not_not.mp ht
    exact (show ∀ᵐ x ∂p.μ, ¬(block 0 n x = u ∧ p.state (shift n x) = t) by
      rw [ae_iff]
      simpa only [not_not] using z).mono (fun _ no _ => no)
  exact r.mono fun _ a e => by_contra fun no => a _ no ⟨e,rfl⟩

theorem live_terminal (p : Law A) (u : Word A n) : terminals p u ⊆ p.active := by
  intro t ht
  obtain ⟨x,⟨_,e⟩,h⟩ := hit (p := p)
    (show p.μ {x | block 0 n x = u ∧ p.state (shift n x) = t} ≠ 0 from ht)
    ((p.moves n).quasiMeasurePreserving.ae p.active_ae)
  exact e ▸ h

theorem smallest (p : Law A) :
    ∃ m, ∃ a : Word A m, ∀ n, ∀ u : Word A n, (terminals p a).ncard ≤ (terminals p u).ncard := by
  let Q := fun r => ∃ m, ∃ a : Word A m, (terminals p a).ncard = r
  have l : ∃ r, Q r := ⟨_,0,Fin.elim0,rfl⟩
  obtain ⟨m,a,e⟩ := Nat.find_spec l
  exact ⟨m,a,fun n u => e.trans_le (Nat.find_min' l ⟨n,u,rfl⟩)⟩

omit [MeasurableSpace A] in
theorem split {a : Word A m} (e : block 0 (m+n) x = Fin.append a u) :
    block 0 m x = a ∧ block 0 n (shift m x) = u := by
  refine ⟨funext fun i => (congrFun e (Fin.castAdd n i)).trans (Fin.append_left a u i),?_⟩
  funext i
  refine Eq.trans ?_ ((congrFun e (Fin.natAdd m i)).trans (Fin.append_right a u i))
  simp [block,shift,add_comm]

theorem universal (T : Transition p) (fin : p.active.Finite) {a : Word A m}
    (hm : ∀ k, ∀ v : Word A k, (terminals p a).ncard ≤ (terminals p v).ncard)
    (e : s ∈ terminals p a) (u : Word A n) : feasible p s u := by
  by_contra bad
  have ban : ∀ᵐ x ∂p.μ, ¬(p.state x = s ∧ block 0 n x = u) := by
    rw [ae_iff]
    simpa only [not_not] using (show p.μ {x | p.state x = s ∧ block 0 n x = u} = 0
      from not_not.mp bad)
  have inc : terminals p (Fin.append a u) ⊆ T.next n u '' (terminals p a \ {s}) := by
    intro t ht
    obtain ⟨x,⟨q,f⟩,ha,tr,avoid⟩ := hit (p := p)
      (show p.μ {x | block 0 (m+n) x = Fin.append a u ∧ p.state (shift (m+n : ℕ) x) = t}
        ≠ 0 from ht)
      ((terminal_ae p a).and ((p.moves m).quasiMeasurePreserving.ae (T.ae.and ban)))
    obtain ⟨l,r⟩ := split q
    refine ⟨_,⟨ha l,fun eq => avoid ⟨eq,r⟩⟩,?_⟩
    rw [←r,tr n,add_at,←Nat.cast_add,f]
  have k := fin.subset (live_terminal p a)
  have l := k.diff (t := {s})
  exact (ncard_diff_singleton_lt_of_mem e k).not_ge
    ((hm _ (Fin.append a u)).trans ((ncard_le_ncard inc (l.image _)).trans
      (ncard_image_le l)))

end CutOverlaps.History.Junction.Cost.Sharp.Intersection
end

/-! All positive limits imply pairwise overlap on one common conull set of futures, with the simultaneous version required for later splices. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Cost.Sharp.Intersection

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m k : ℕ} {u : Word A n} {x y z : Path A}

theorem rectangle (h : s ∈ p.active) : ∀ᵐ y ∂futureLaw p s,
    ∀ᵐ x ∂p.pair.fst, x ∈ core p s → x ∈ support p y := by
  letI := probability h
  have m : MeasurableSet {z : Stream A × Stream A | z.1 ∈ core p s →
      z.1 ∈ support p z.2} := by
    have e : {z : Stream A × Stream A | z.1 ∈ core p s → z.1 ∈ support p z.2} =
        (Prod.fst ⁻¹' core p s)ᶜ ∪ {z | z.1 ∈ support p z.2} := by
      ext z; exact imp_iff_not_or
    rw [e]
    exact (measurable_fst (core_m h)).compl.union (support_m p)
  refine (Measure.ae_ae_comm m).mp ?_
  apply ae_of_all
  intro x
  by_cases hx : x ∈ core p s
  · exact ((core_iff h x).mp hx).mono (fun _ a _ => a)
  exact ae_of_all _ (fun _ a => (hx a).elim)

theorem eligible (p : Law A) :
    ∀ᵐ y ∂p.pair.snd, p.right y ∈ p.active ∧
      ∀ᵐ x ∂p.pair.fst, x ∈ core p (p.right y) → x ∈ support p y := by
  have active : ∀ᵐ y ∂p.pair.snd, p.right y ∈ p.active := by
    have m : MeasurableSet {y : Stream A | p.right y ∈ p.active} :=
      p.right_m (Set.to_countable p.active).measurableSet
    rw [←(future_map p).map_eq,ae_map_iff future_m.aemeasurable m]
    filter_upwards [p.agree,p.active_ae] with x e h
    rwa [←e]
  have given (s : ℕ) : ∀ᵐ y ∂p.pair.snd, s ∈ p.active → p.right y = s →
      ∀ᵐ x ∂p.pair.fst, x ∈ core p s → x ∈ support p y := by
    by_cases h : s ∈ p.active
    · have c := rectangle h
      rw [futureLaw,ProbabilityTheory.cond,
        Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)),
        ae_restrict_iff' (level_m p s)] at c
      exact c.mono (fun _ a _ => a)
    exact ae_of_all _ (fun _ a => (h a).elim)
  filter_upwards [active,ae_all_iff.mpr given] with y hy h
  exact ⟨hy,h _ hy rfl⟩

theorem all_overlap (h : ∀ s ∈ p.active, Positive p s) : PairwiseOverlap p := by
  refine ⟨_,eligible p,?_⟩
  rintro y ⟨hy,ay⟩ z ⟨_,az⟩ same
  have pos := pos_iff_ne_zero.mpr ((positive_iff hy).mp (h _ hy))
  apply pos.trans_le
  apply measure_mono_ae
  filter_upwards [ay,az] with x hx hx' a
  exact ⟨hx a,hx' (same ▸ a)⟩

end CutOverlaps.History.Junction.Cost.Sharp.Intersection
end

/-! Every positive state admits every word, without assuming any Markov property of the states. Visit a given state after a minimal word and the extended word still has minimal terminal support. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Cost.Sharp.Intersection

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m k : ℕ} {u : Word A n} {x y z : Path A}

omit [MeasurableSpace A] in
theorem concatenate (x : Path A) (n k : ℕ) :
    block 0 (n+k) x = Fin.append (block 0 n x) (block 0 k (shift n x)) := by
  apply List.ofFn_injective
  rw [Scheme.append_letters,Scheme.letters,Scheme.letters,Scheme.letters,chunk_add]

theorem decrease (T : Transition p) (fin : p.active.Finite) (a : Word A m) (u : Word A n) :
    (terminals p (Fin.append a u)).ncard ≤ (terminals p a).ncard := by
  have sub : terminals p (Fin.append a u) ⊆ T.next n u '' terminals p a := by
    intro t ht
    obtain ⟨x,⟨q,f⟩,ha,tr⟩ := hit (p := p)
      (show p.μ {x | block 0 (m+n) x = Fin.append a u ∧ p.state (shift (m+n : ℕ) x) = t}
        ≠ 0 from ht)
      ((terminal_ae p a).and ((p.moves m).quasiMeasurePreserving.ae T.ae))
    obtain ⟨l,r⟩ := split q
    refine ⟨_,ha l,?_⟩
    rw [←r,tr n,add_at,←Nat.cast_add,f]
  have k := fin.subset (live_terminal p a)
  exact (ncard_le_ncard sub (k.image _)).trans (ncard_image_le k)

variable [Countable A]

theorem all_words (h : Full p) (fin : p.active.Finite) (T : Transition p)
    (hs : s ∈ p.active) (u : Word A n) : feasible p s u := by
  obtain ⟨m,a,small⟩ := smallest p
  have visit := (p.moves m).quasiMeasurePreserving.ae (p.visit (p.cell_m s) hs)
  have can : ∀ᵐ x ∂p.μ, ∀ i : ℕ, ∀ w : Word A i, block 0 i x = w →
      p.state (shift i x) ∈ terminals p w :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr (terminal_ae p)
  obtain ⟨x,hx,⟨k,hk⟩,good⟩ := hit (p := p) (word_pos h a) (visit.and can)
  let v := block 0 k (shift m x)
  have e : block 0 (m+k) x = Fin.append a v := by
    rw [concatenate,show block 0 m x = _ from hx]
  change p.state (shift k (shift m x)) = s at hk
  rw [add_at,←Nat.cast_add] at hk
  have hs' : s ∈ terminals p (Fin.append a v) := hk ▸ good _ _ e
  exact universal T fin (fun _ l => (decrease T fin a v).trans (small _ l)) hs' u

end CutOverlaps.History.Junction.Cost.Sharp.Intersection
end

/-! Equal actions on the active states can be found by counting. They carry any common suffix to the same terminal state, along regular paths. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Cost.Sharp.Intersection

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m k : ℕ} {u : Word A n} {x y z : Path A}

namespace Transition
variable (T : Transition p)

def action (u : Word A n) : p.active → p.active :=
  fun s => ⟨T.next n u s.1,T.valid n u s.1⟩

def track (x : Path A) :=
  ∀ n : ℕ, T.next n (block 0 n x) (p.state x) = p.state (shift n x)

def regular (n : ℕ) (x : Path A) := p.state x ∈ p.active ∧ T.track x ∧ T.track (shift n x)

theorem regular_ae (n : ℕ) : ∀ᵐ x ∂p.μ, T.regular n x :=
  p.active_ae.and (T.ae.and ((p.moves n).quasiMeasurePreserving.ae T.ae))

theorem same_end {v : Word A n} (e : T.action u = T.action v)
    (hx : T.regular n x) (hy : T.regular n y)
    (a : block 0 n x = u) (b : block 0 n y = v) (r : p.state x = p.state y)
    (q : block 0 k (shift n x) = block 0 k (shift n y)) :
    p.state (shift ((n+k:ℕ):ℤ) x) = p.state (shift ((n+k:ℕ):ℤ) y) := by
  have mid : p.state (shift n x) = p.state (shift n y) := by
    rw [←hx.2.1 n,←hy.2.1 n,a,b,←r]
    exact congrArg Subtype.val (congrFun e ⟨p.state x,hx.1⟩)
  rw [Nat.cast_add,←add_at,←add_at,←hx.2.2 k,←hy.2.2 k,q,mid]

theorem duplicate (fin : p.active.Finite) :
    ∃ r : ℕ, ∀ n : ℕ, ∀ F : (Fin r → Bool) → Word A n,
      ∃ i j, i ≠ j ∧ T.action (F i) = T.action (F j) := by
  letI := fin.fintype
  let M := Fintype.card (p.active → p.active)
  refine ⟨M,fun _ F => ?_⟩
  by_contra! bad
  have inj : Function.Injective (T.action ∘ F) := fun i j e => by_contra fun ne => bad i j ne e
  have h : Fintype.card (Fin M → Bool) ≤ M := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at h
  exact Nat.lt_two_pow_self.not_ge h

end Transition

end CutOverlaps.History.Junction.Cost.Sharp.Intersection
end

/-! Transfer any countable collection of conull requirements to pasts admitted by almost every future with the chosen state. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Cost.Sharp.Intersection

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m k : ℕ} {u : Word A n} {x y z : Path A}

def entrance (p : Law A) (t : ℕ) := past ⁻¹' core p t

theorem entrance_m (h : t ∈ p.active) : MeasurableSet (entrance p t) :=
  past_m (core_m h)

theorem entrance_pos (h : t ∈ p.active) (b : Positive p t) : p.μ (entrance p t) ≠ 0 :=
  ((past_map p).measure_preimage (core_m h).nullMeasurableSet).trans_ne
    ((positive_iff h).mp b)

theorem permitted (h : t ∈ p.active) {Q : Path A → Prop} (q : ∀ᵐ x ∂p.μ, Q x) :
    ∀ᵐ x ∂p.μ, x ∈ entrance p t →
      p.state x = t ∧ ∀ᵐ y ∂p.μ, p.state y = t → Q (splice 0 (x,y)) := by
  filter_upwards [right_to_left (p.agree.and q)] with x hx m
  have r := core_path h x m
  have v := p.agree.and (r.and hx)
  obtain ⟨y,hy,ey,b,c⟩ := hit (p := p) (show p.μ (p.cell t) ≠ 0 from h) v
  have state := (c (b hy)).1
  rw [Law.state,splice_past,splice_future] at state
  refine ⟨state.trans (ey.symm.trans hy),?_⟩
  filter_upwards [r,hx] with z hz ez e
  exact (ez (hz e)).2

def clean (p : Law A) (t : ℕ) (U : Set (Path A)) (x : Path A) :=
  p.state x = t ∧ ∀ᵐ y ∂p.μ, p.state y = t → ∀ n : ℕ,
    shift (-(n:ℤ)) (splice 0 (x,y)) ∈ U

theorem eventually_clean (h : t ∈ p.active) (b : Positive p t)
    {U : Set (Path A)} (q : ∀ᵐ x ∂p.μ, x ∈ U) (n : ℕ) :
    ∀ᵐ x ∂p.μ, ∃ k : ℕ, clean p t U (shift ((n+k:ℕ):ℤ) x) := by
  have a : ∀ᵐ x ∂p.μ, ∀ m : ℕ, shift (-(m:ℤ)) x ∈ U :=
    ae_all_iff.mpr fun m => (p.moves_back m).quasiMeasurePreserving.ae q
  have all : ∀ᵐ x ∂p.μ, ∀ m : ℕ, shift m x ∈ entrance p t → clean p t U (shift m x) :=
    ae_all_iff.mpr fun m => (p.moves m).quasiMeasurePreserving.ae (permitted h a)
  have v := (p.moves n).quasiMeasurePreserving.ae (p.visit (entrance_m h) (entrance_pos h b))
  filter_upwards [all,v] with x hx hv
  obtain ⟨k,hk⟩ := hv
  rw [add_at,←Nat.cast_add] at hk
  exact ⟨k,hx _ hk⟩

end CutOverlaps.History.Junction.Cost.Sharp.Intersection
end

/-! Splicing after a common suffix leaves the future following the two distinct initial words identical. The suffix may have length zero. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Cost.Sharp.Intersection

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m k : ℕ} {u : Word A n} {x y z : Path A}

omit [MeasurableSpace A] in
theorem shift_splice (x y : Path A) (l : ℕ) :
    shift (-(l:ℤ)) (splice 0 (shift l x,shift l y)) = splice l (x,y) := by
  funext i
  simp only [shift,splice,neg_add_cancel_right]
  split_ifs <;> first | rfl | omega

omit [MeasurableSpace A] in
theorem earlier (x y : Path A) (l : ℕ) : past (splice l (x,y)) = past x := by
  funext i
  change splice l (x,y) (-(i:ℤ)-1) = _
  rw [splice,if_pos (by omega)]
  rfl

omit [MeasurableSpace A] in
theorem keep_block (x y : Path A) (n k : ℕ) :
    block 0 n (splice ((n+k:ℕ):ℤ) (x,y)) = block 0 n x := by
  funext i
  simp only [block,splice,Nat.cast_zero,zero_add]
  exact if_pos (by omega)

omit [MeasurableSpace A] in
theorem same_future (a : block 0 k (shift n x) = block 0 k (shift n y)) :
    Junction.future (shift n (splice ((n+k:ℕ):ℤ) (x,y))) =
      Junction.future (shift n y) := by
  funext i
  simp only [future_at,shift,splice]
  split
  · have e := congrFun a (⟨i,by omega⟩ : Fin k)
    simpa only [block,Nat.cast_zero,zero_add,shift] using e
  rfl

omit [MeasurableSpace A] in
theorem same_exterior (x : Path A)
    (a : Junction.future (shift n y) = Junction.future (shift n z)) :
    Bridge.exterior n (splice 0 (x,y)) = Bridge.exterior n (splice 0 (x,z)) := by
  rw [(Bridge.first_glue ..).2,(Bridge.first_glue ..).2,←sew_of,←sew_of,a]

def collision (p : Law A) (u v : Word A n) :=
  ∀ U : Set (Path A), (∀ᵐ x ∂p.μ, x ∈ U) →
    ∃ x ∈ U, ∃ y ∈ U, p.state x = p.state y ∧ block 0 n x = u ∧ block 0 n y = v ∧
      Junction.future (shift n x) = Junction.future (shift n y)

end CutOverlaps.History.Junction.Cost.Sharp.Intersection
end

/-! One positive limiting intersection suffices for a same-state pair of words to have a common final future in every conull set. We only use finite words of positive probability and one splice in a positive rectangle. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Cost.Sharp.Intersection

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m k : ℕ} {u : Word A n} {x y z : Path A}

variable [Countable A]

theorem force_collision (h : Full p) (fin : p.active.Finite)
    (hs : t ∈ p.active) (pos : Positive p t) (T : Transition p)
    {v : Word A n} (same : T.action u = T.action v) : collision p u v := by
  intro U full
  obtain ⟨x,hx,rx,k,good⟩ := hit (p := p) (word_pos h u)
    ((T.regular_ae n).and (eventually_clean hs pos full n))
  let suffix := block 0 k (shift n x)
  have ok := all_words h fin T rx.1 (Fin.append v suffix)
  have use_end := (p.moves (n+k)).quasiMeasurePreserving.ae good.2
  obtain ⟨y,⟨sy,word⟩,hy,ry,splice_ok⟩ := hit (p := p)
    (show p.μ {y | p.state y = p.state x ∧ block 0 (n+k) y = Fin.append v suffix} ≠ 0 from ok)
    (full.and ((T.regular_ae n).and use_end))
  obtain ⟨a,b⟩ := split word
  have eq := T.same_end same rx ry hx a sy.symm b.symm
  have end_state : p.state (shift ((n+k:ℕ):ℤ) y) = t := eq.symm.trans good.1
  have mem := splice_ok end_state (n+k)
  rw [shift_splice] at mem
  refine ⟨_,mem,y,hy,?_,(keep_block x y n k).trans hx,a,same_future b.symm⟩
  exact (congrArg p.left (earlier x y _)).trans sy.symm

end CutOverlaps.History.Junction.Cost.Sharp.Intersection
end
