import CutOverlaps.JunctionTrail

/-! The extremely short descriptions on a window have small
stationary probability. This is the zero-translation case of the slide estimate. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {K : Set (Submodule ℝ E)} {η : ℝ} {ν : Measure (Path A)} [IsProbabilityMeasure ν]

variable {G U : Set (Path A)} {z q : E} {c : ℝ}
open Metric

variable {θ : ℝ} {T : Trial A}

def Scale (b : ℝ) := ∃ M : ℕ, 0 < M ∧ Real.exp b = M

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem Scale.nested (s : Scale b) (W : Submodule ℝ E) (S : Similarities A E)
    (u : ℝ) : nest (watch S W 0 (u+b)) (watch S W 0 u) := by
  obtain ⟨_,p,h⟩ := s
  exact nest_watch p h

theorem Scale.nonneg (s : Scale b) : 0 ≤ b := by
  obtain ⟨M,p,h⟩ := s
  apply Real.one_le_exp_iff.mp
  rw [h]
  exact_mod_cast Nat.succ_le_of_lt p

theorem dying {a c : ℝ} (n : c < 0) :
    Tendsto (fun b : ℝ => a * Real.exp (c*b)) atTop (𝓝 0) := by
  have l := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg n)
  simpa only [Function.comp_def,id_eq,mul_zero] using l.const_mul a

theorem very_short (d : IntegrableWords p S) (w : S.stable p W)
    (l : θ < S.D p W) (pe : 0 < ε) :
    ∀ᶠ b in atTop, Scale b → ∀ u : ℝ, 0 ≤ u → p.μ.real (likely p S W u b θ) ≤ ε := by
  obtain ⟨κ,k,l⟩ := exists_between l
  obtain ⟨R,_,bd⟩ := d.bounded
  obtain ⟨a,r,_⟩ := crossings d
  have p₃ : 0 < ε/3 := by positivity
  have ev := prepare r (stationary_family d w l) bd W p₃ p₃
  have z := dying (a := countFactor E 1 0 R) (sub_neg.mpr k)
  filter_upwards [ev,z.eventually_lt_const p₃] with b hb small s u pu
  obtain ⟨F,mf,c,f⟩ := hb u pu
  have ss : Slide W 1 0 (u+b) 1 0 :=
    ⟨one_pos,le_rfl,map_zero _,Or.inl le_rfl,by simp⟩
  have a := trial_total ((pass r.here u 0).total p) mf c f p₃ ss le_rfl rfl s.nonneg
    (by rw [Nat.cast_one]; exact Real.one_le_exp_iff.mpr s.nonneg) (s.nested _ _ _) θ
  rw [Finset.sum_range_one,Nat.cast_one,one_mul] at a
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (a.trans ?_)
  · intro x hx
    exact ⟨x,hx,by simp [Real.exp_pos]⟩
  linarith only [small]

end Flight

end CutOverlaps.History.Junction
end

/-! The stationary entropy window and the scarcity of unusually
short descriptions force a short list carrying nearly all the mass. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {K : Set (Submodule ℝ E)} {η : ℝ} {ν : Measure (Path A)} [IsProbabilityMeasure ν]

variable {G U : Set (Path A)} {z q : E} {c : ℝ}
open Metric

variable {θ : ℝ} {T : Trial A}

theorem common (d : IntegrableWords p S) (w : S.stable p W)
    (l : S.D p W < θ) (pe : 0 < ε) :
    ∀ᶠ b in atTop, Scale b → ∀ u : ℝ, 0 ≤ u →
      p.μ.real (likely p S W u b θ)ᶜ ≤ ε := by
  let D := S.D p W
  let η := (θ-D)*ε/(2+|D|)
  have g : 0 < θ-D := sub_pos.mpr l
  have e : 0 < η := by unfold η; positivity
  have z : η * (2+|D|) = (θ-D)*ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [very_short d w (sub_lt_self D e) e,translated_window d w e,
    eventually_gt_atTop (0:ℝ)] with b h a pb s u pu
  let q := p.μ.real (likely p S W u b θ)ᶜ
  have u₀ : D-η ≤ |D| := (sub_le_self _ e.le).trans (le_abs_self D)
  have x := Forecast.spread (s.nested W S u) (translates d W 0 (u+b)).1
    (translates d W 0 u).1 (b := θ*b) (mul_nonneg (abs_nonneg D) pb.le)
    (mul_le_mul_of_nonneg_right u₀ pb.le)
  have y := x.trans (a u 0)
  change (D-η)*b + (θ*b-(D-η)*b)*q -
    |D| * b*p.μ.real (likely p S W u b (D-η)) ≤ (D+η)*b at y
  have f : (θ-D)*q ≤ (θ-D)*ε := by
    apply (mul_le_mul_iff_left₀ pb).mp
    linarith only [y,congrArg (· * b) z,
      mul_le_mul_of_nonneg_left (h s u pu) (mul_nonneg (abs_nonneg D) pb.le),
      mul_nonneg (mul_nonneg e.le pb.le) (show 0 ≤ q from measureReal_nonneg)]
  exact (mul_le_mul_iff_right₀ g).mp f

end Flight

end CutOverlaps.History.Junction
end

/-! A displacement test phrased in terms of hereditary mass
inequalities on pairs of measurable events. It does not need a lifted chain. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {K : Set (Submodule ℝ E)} {η : ℝ} {ν : Measure (Path A)} [IsProbabilityMeasure ν]

variable {G U : Set (Path A)} {z q : E} {c : ℝ}
open Metric

variable {θ : ℝ} {T : Trial A}

def Travels (S : Similarities A E) (ν : Measure (Path A)) (W : Submodule ℝ E)
    (z : E) (t δ : ℝ) : Prop :=
  ∀ G H : Set (Path A), MeasurableSet G → MeasurableSet H →
    (∀ x ∈ G, ∀ y, dist (S.project W y + z) (S.project W x) ≤ δ * Real.exp (-t) → y ∈ H) →
    ν.real G ≤ ν.real H + δ

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem Travels.repeat (h : Travels S ν W z t δ) (pd : 0 < δ) (G : Set (Path A)) (i : ℕ) :
    ν.real G ≤ ν.real (trail S W G z t ((i+1:ℕ)*δ) i) + i*δ := by
  induction i with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_one,zero_add,one_mul]
    exact measureReal_mono (fun x hx => ⟨x,hx,by simpa using mul_pos pd (Real.exp_pos (-t))⟩)
  | succ i ih =>
    have step : ∀ x ∈ trail S W G z t ((i+1:ℕ)*δ) i, ∀ y,
        dist (S.project W y + z) (S.project W x) ≤ δ * Real.exp (-t) →
        y ∈ trail S W G z t ((i+1+1:ℕ)*δ) (i+1) := by
      rintro x ⟨q,hq,e⟩ y ey
      refine ⟨q,hq,?_⟩
      rw [Nat.cast_succ (i+1),add_mul,one_mul,add_mul,add_comm _ (δ * Real.exp _)]
      refine lt_of_le_of_lt (dist_triangle _ (S.project W x + (i:ℝ) • z) _)
        (add_lt_add_of_le_of_lt ?_ e)
      rw [Nat.cast_succ,add_smul,one_smul,add_comm _ z,←add_assoc,dist_add_right]
      exact ey
    have a := h _ _ (trail_m _ _ _ _ _ _ _) (trail_m _ _ _ _ _ _ _) step
    rw [Nat.cast_succ i,add_mul,one_mul]
    push_cast at ih a ⊢
    linarith only [ih,a]

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem Travels.many (h : Travels S ν W z t δ) (pd : 0 < δ)
    (l : M*δ ≤ 1/4) (g : 3/4 ≤ ν.real G) :
    (M:ℝ)/2 ≤ ∑ i ∈ Finset.range M, ν.real (trail S W G z t 1 i) := by
  have a (i) (hi : i ∈ Finset.range M) : (1:ℝ)/2 ≤ ν.real (trail S W G z t 1 i) := by
    have e := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ) |>.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) pd.le
    have sub : trail S W G z t ((i+1:ℕ)*δ) i ⊆ trail S W G z t 1 i := by
      rintro x ⟨y,hy,z⟩
      exact ⟨y,hy,z.trans_le (mul_le_mul_of_nonneg_right
        (e.trans (l.trans (by norm_num))) (Real.exp_pos _).le)⟩
    have q := (h.repeat pd G i).trans (add_le_add (measureReal_mono sub) le_rfl)
    rw [Nat.cast_succ] at e
    linarith only [q,l,e,g,pd]
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one_div] using
    Finset.sum_le_sum a

end Flight

end CutOverlaps.History.Junction
end

/-! The displacement obstruction on all but a small set of
pasts. Uniformity over the line is preserved when the row is remixed. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {K : Set (Submodule ℝ E)} {η : ℝ} {ν : Measure (Path A)} [IsProbabilityMeasure ν]

variable {G U : Set (Path A)} {z q : E} {c : ℝ}
open Metric

variable {θ : ℝ} {T : Trial A}

def Rigid (p : Law A) (S : Similarities A E) (W : Submodule ℝ E)
    (t c C δ : ℝ) (y : Stream A) : Prop :=
  ∀ J ∈ S.Lines p W, ∀ z : E, proj J z = 0 →
    ‖z‖ ∈ Icc (c * Real.exp (-t)) (C * Real.exp (-t)) →
    ¬ Travels S (p.fresh y) W z t δ

theorem stop_motion (pc : 0 < c) (pC : 0 ≤ C)
    (pd : 0 < δ) (pm : 0 < M) (scale : Real.exp b = M) (small : M*δ ≤ 1/4)
    (_pe : 0 < ε) (mU : MeasurableSet U) (cost : p.μ.real U ≤ (1/16)*(ε/2))
    (good : ∀ᵐ x ∂p.μ, x ∉ U → ReadyRow p S (S.Lines p W) W u b κ (1/16) R T x)
    (most : p.μ.real (likely p S W u b θ)ᶜ ≤ (1/4)*(ε/2))
    (tight : countFactor E c C R * Real.exp ((θ-κ)*b) < (M:ℝ)/4) :
    p.pasts.real {y | ¬Rigid p S W (u+b) c C δ y} ≤ ε := by
  let G := likely p S W u b θ
  have mG : MeasurableSet G := heavy_m _ _ _ _
  let F := {y | 1/16 < (p.fresh y).real U}
  let H := {y | 1/4 < (p.fresh y).real Gᶜ}
  have f : p.pasts.real F ≤ ε/2 := cheap_mass p.regroup mU (by norm_num) cost
  have g : p.pasts.real H ≤ ε/2 := cheap_mass p.regroup mG.compl (by norm_num) most
  refine le_trans ?_ ((measureReal_union_le _ _).trans ((add_le_add f g).trans_eq (add_halves _)))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [Clock.regular p,Slice.conditional_ae past_m good] with y h q bad
  by_contra u₀
  apply bad
  intro J j z hz ez moves
  have ss : Slide J c C (u+b) M z := ⟨pc,pC,hz,Or.inr ez.1,ez.2⟩
  have s : Scale b := ⟨_,pm,scale⟩
  have a := trial_total (T.conditional h) mU (not_lt.mp (not_or.mp u₀).1)
    q (by norm_num) ss j.1 j s.nonneg scale.ge (s.nested W S u) θ
  have k : (3:ℝ)/4 ≤ (p.fresh y).real G := by
    have e : (p.fresh y).real Gᶜ ≤ 1/4 := not_lt.mp (not_or.mp u₀).2
    rw [measureReal_compl mG,probReal_univ] at e
    linarith
  have o := (moves.many pd small k).trans a
  linarith only [tight,o,show (0:ℝ) < M by exact_mod_cast pm]

end Flight

end CutOverlaps.History.Junction
end

/-! A uniform displacement test at a deterministic scale. Only
one direction-free exceptional set is incurred at each chosen depth. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {K : Set (Submodule ℝ E)} {η : ℝ} {ν : Measure (Path A)} [IsProbabilityMeasure ν]

variable {G U : Set (Path A)} {z q : E} {c : ℝ}
open Metric

variable {θ : ℝ} {T : Trial A}

theorem rigid (d : IntegrableWords p S) (w : S.stable p W)
    (l : W < (S.carrier p).direction) (strict : S.StrictAt p W) (bridges : S.CommonPieces p)
    (pc : 0 < c) (pC : 0 ≤ C) (pe : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℝ in atTop,
      p.pasts.real {y | ¬Rigid p S W t c C δ y} ≤ ε := by
  obtain ⟨R,_,bd⟩ := d.bounded
  obtain ⟨a,r,_⟩ := crossings d
  obtain ⟨κ,pk,h⟩ := axes_family d w l strict bridges
  obtain ⟨θ,f,g⟩ := exists_between (show S.D p W < κ+1 by linarith only [pk])
  have x := prepare r h bd W (show (0:ℝ) < 1/16 by norm_num)
    (show (0:ℝ) < (1/16)*(ε/2) by positivity)
  have y := common d w f (show (0:ℝ) < (1/4)*(ε/2) by positivity)
  have v := dying (a := countFactor E c C R) (show θ-κ-1 < 0 by linarith only [g])
  have z := v.eventually_lt_const (show (0:ℝ) < 1/4 by norm_num)
  have s := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨M,⟨e₁,e₂,e₃⟩,pm⟩ :=
    ((s.eventually (x.and (y.and z))).and (eventually_gt_atTop (0:ℕ))).exists
  let b := Real.log M
  have pM : (0:ℝ) < M := by exact_mod_cast pm
  have eb : Real.exp b = M := Real.exp_log pM
  have tight : countFactor E c C R * Real.exp ((θ-κ)*b) < (M:ℝ)/4 := by
    change countFactor E c C R * Real.exp ((θ-κ-1)*b) < 1/4 at e₃
    rw [sub_mul,one_mul,Real.exp_sub,eb,←mul_div_assoc,div_lt_iff₀ pM] at e₃
    linarith only [e₃]
  let δ := 1/(4*M:ℝ)
  have pd : 0 < δ := by unfold δ; positivity
  have low : M*δ ≤ 1/4 := by unfold δ; exact le_of_eq (by field_simp)
  refine ⟨δ,pd,?_⟩
  filter_upwards [eventually_ge_atTop b] with t ht
  let u := t-b
  have pu := sub_nonneg.mpr ht
  obtain ⟨U,mU,cU,q⟩ := e₁ u pu
  have o := stop_motion pc pC pd pm eb low pe mU cU q (e₂ ⟨_,pm,eb⟩ u pu) tight
  rwa [show u+b=t from sub_add_cancel _ _] at o

end Flight

end CutOverlaps.History.Junction
end

/-! A finite window determines a bounded observable off a small
exception, up to any fixed accuracy. The upcoming exchange fixes the entire
exterior, so approximation at a two-sided collar suffices. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
open Clock

variable {ε δ σ : ℝ}

omit [Nonempty A] in
theorem local_scalar (p : Law A) {f : Path A → ℝ} (m : Measurable f)
    (b : ∀ x, f x ∈ Icc (0:ℝ) 1) (pe : 0 < ε) (pd : 0 < δ) :
    ∃ L : ℕ, ∃ G : Set (Path A), MeasurableSet G ∧ p.μ.real G ≤ ε ∧
      ∀ x ∉ G, ∀ y ∉ G, Bridge.collar L x = Bridge.collar L y → f x ≤ f y + δ := by
  have it := (integrable_const (μ := p.μ) (1:ℝ)).mono_nonneg m.aestronglyMeasurable
    (ae_of_all _ fun _ => (b _).1) (ae_of_all _ fun _ => (b _).2)
  have sm : StronglyMeasurable[⨆ n, Bridge.collars A n] f := by
    rw [Bridge.collars_full]
    exact m.stronglyMeasurable
  have lim := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp
    (it.tendsto_eLpNorm_condExp (ℱ := Bridge.collars A) sm)
  rw [ENNReal.toReal_zero] at lim
  obtain ⟨L,h⟩ := (lim.eventually_lt_const (mul_pos (half_pos pd) pe)).exists
  let g := p.μ[f | Bridge.collars A L]
  have u : StronglyMeasurable[(inferInstance : MeasurableSpace
      (Word A L × Word A L)).comap (Bridge.collar L)] g := stronglyMeasurable_condExp
  obtain ⟨q,_,eq⟩ := u.exists_eq_measurable_comp
  have ig : Integrable g p.μ := integrable_condExp
  change (eLpNorm (g - f) 1 p.μ).toReal < δ/2 * ε at h
  rw [eLpNorm_one_eq_lintegral_enorm,←integral_norm_eq_lintegral_enorm
    (ig.sub it).aestronglyMeasurable] at h
  let G := {x | δ/2 ≤ ‖(g-f) x‖}
  have mg : MeasurableSet G := measurableSet_le measurable_const
    ((stronglyMeasurable_condExp.measurable.mono ((Bridge.collars A).le L) le_rfl).sub m).norm
  have e := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (ig.sub it).norm (δ/2)
  refine ⟨L,G,mg,(mul_le_mul_iff_right₀ (half_pos pd)).mp (e.trans h.le),?_⟩
  intro x hx y hy same
  have a : ‖(g-f) x‖ < δ/2 := lt_of_not_ge hx
  have c : ‖(g-f) y‖ < δ/2 := lt_of_not_ge hy
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_lt,eq,Function.comp_apply,same] at a
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_lt,eq,Function.comp_apply] at c
  linarith only [a.1,c.2]

end Flight

end CutOverlaps.History.Junction
end

/-! Simultaneous approximation of the cell probabilities of a
finite list, with a common collar. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
open Clock

variable {ε δ σ : ℝ}

omit [Nonempty A] in
theorem local_list (p : Law A) {I : Type*} (s : Finset I)
    (f : I → Path A → ℝ) (m : ∀ i, Measurable (f i))
    (b : ∀ i x, f i x ∈ Icc (0:ℝ) 1) (pe : 0 < ε) (pd : 0 < δ) :
    ∃ L : ℕ, ∃ G : Set (Path A), MeasurableSet G ∧ p.μ.real G ≤ ε ∧
      ∀ x ∉ G, ∀ y ∉ G, Bridge.collar L x = Bridge.collar L y →
        ∀ i ∈ s, f i x ≤ f i y + δ := by
  induction s using Finset.induction_on generalizing ε with
  | empty => exact ⟨0,∅,MeasurableSet.empty,by simpa using pe.le,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨k,G,mg,cg,z⟩ := ih (half_pos pe)
    obtain ⟨l,H,mh,ch,v⟩ := local_scalar p (m i) (b i) (half_pos pe) pd
    refine ⟨max k l,G ∪ H,mg.union mh,(measureReal_union_le _ _).trans
      ((add_le_add cg ch).trans_eq (add_halves _)),?_⟩
    intro x hx y hy e j hj
    have eq (n) (a : n ≤ max k l) : Bridge.collar n x = Bridge.collar n y := by
      rw [←Bridge.collar_nest a x,←Bridge.collar_nest a y,e]
    rcases Finset.mem_insert.mp hj with rfl|u
    · exact v x (not_or.mp hx).2 y (not_or.mp hy).2 (eq _ (le_max_right _ _))
    exact z x (not_or.mp hx).1 y (not_or.mp hy).1 (eq _ (le_max_left _ _)) _ u

end Flight

end CutOverlaps.History.Junction
end

/-! A coupling-free transfer principle for nearby rounded
probabilities, valid simultaneously for all bounded paired tests. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

namespace Forecast
open Report
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [Countable I] [Countable J] {X : Report Ω I} {Y : Report Ω J}

theorem bounded_integrable (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (mf : Measurable f) (b : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    Integrable f μ := (integrable_const (1:ℝ)).mono_nonneg mf.aestronglyMeasurable
      (ae_of_all _ fun _ => (b _).1) (ae_of_all _ fun _ => (b _).2)

theorem finite_sum (X : Report Ω I) (s : Finset I) (full : ∀ x, X x ∈ s)
    {u : I → ℝ} (ub : ∀ i, u i ∈ Icc (0:ℝ) 1) :
    (∫ x, u (X x) ∂μ) = ∑ i ∈ s, mass μ X i * u i := by
  have e : (⋃ i ∈ s, X.fibre i) = univ :=
    eq_univ_of_forall fun x => mem_iUnion₂.mpr ⟨_,full x,rfl⟩
  have h := integral_biUnion_finset (s := X.fibre) s
    (fun i _ => X.fibre_m i) (X.separate.set_pairwise _) (fun i _ =>
      (bounded (ν := μ) (Y := X) ub).integrableOn)
  simpa only [e,setIntegral_univ,X.split] using h

theorem agree (X : Report Ω I) (s : Finset I) (full : ∀ x, X x ∈ s)
    {δ : ℝ} (pd : 0 ≤ δ)
    (close : ∀ i ∈ s, mass μ X i ≤ mass ν X i + δ)
    {f g : Ω → ℝ} (mf : Measurable f) (mg : Measurable g)
    (bf : ∀ x, f x ∈ Icc (0:ℝ) 1) (bg : ∀ x, g x ∈ Icc (0:ℝ) 1)
    (a : ∀ x y, X x = X y → f x ≤ g y) :
    (∫ x, f x ∂μ) ≤ (∫ x, g x ∂ν) + s.card*δ := by
  let R := fun i => insert (0:ℝ) (f '' X.fibre i)
  let u := fun i => sSup (R i)
  have ne (i) : (R i).Nonempty := ⟨0,Or.inl rfl⟩
  have b (i) : 1 ∈ upperBounds (R i) := by
    rintro _ (rfl|⟨x,_,rfl⟩)
    · exact zero_le_one
    exact (bf x).2
  have bu (i) : u i ∈ Icc (0:ℝ) 1 :=
    ⟨le_csSup ⟨_,b i⟩ (Or.inl rfl),csSup_le (ne i) (b i)⟩
  have l (x) : f x ≤ u (X x) := le_csSup ⟨_,b _⟩ (Or.inr ⟨x,rfl,rfl⟩)
  have r (y) : u (X y) ≤ g y := by
    apply csSup_le (ne _)
    rintro _ (rfl|⟨x,hx,rfl⟩)
    · exact (bg _).1
    exact a _ _ hx
  refine (integral_mono (bounded_integrable μ mf bf) (bounded (Y := X) bu) l).trans ?_
  refine le_trans ?_ (add_le_add (integral_mono (bounded (Y := X) bu)
    (bounded_integrable ν mg bg) r) le_rfl)
  rw [finite_sum X s full bu,finite_sum (μ := ν) X s full bu,
    ←nsmul_eq_mul,←Finset.sum_const,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  exact (mul_le_mul_of_nonneg_right (close _ hi) (bu _).1).trans
    (by rw [add_mul]; exact add_le_add le_rfl (mul_le_of_le_one_right pd (bu _).2))

end Forecast

end CutOverlaps.History.Junction
end

/-! The point laws after endpoints with a common collar are
uniformly close at any fixed physical resolution. This is enough because
the universal depth was selected in a bounded horizon. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {K : Set (Submodule ℝ E)} {η : ℝ} {ν : Measure (Path A)} [IsProbabilityMeasure ν]

variable {G U : Set (Path A)} {z q : E} {c : ℝ}
open Metric

variable {σ : ℝ} {μ : Measure (Path A)} [IsProbabilityMeasure μ]

def CloseRows (S : Similarities A E) (μ ν : Measure (Path A)) (σ δ : ℝ) : Prop :=
  ∀ f g : Path A → ℝ, Measurable f → Measurable g →
    (∀ x, f x ∈ Icc (0:ℝ) 1) → (∀ x, g x ∈ Icc (0:ℝ) 1) →
    (∀ x y, dist (S.Y x) (S.Y y) ≤ σ → f x ≤ g y) →
      (∫ x, f x ∂μ) ≤ (∫ x, g x ∂ν) + δ

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E] [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
theorem CloseRows.events (h : CloseRows S μ ν σ δ)
    (m : MeasurableSet G) (n : MeasurableSet U)
    (l : ∀ x ∈ G, ∀ y, dist (S.Y x) (S.Y y) ≤ σ → y ∈ U) :
    μ.real G ≤ ν.real U + δ := by
  have e := h (G.indicator (fun _ => 1)) (U.indicator (fun _ => 1))
    (measurable_const.indicator m) (measurable_const.indicator n)
    (fun x => by by_cases a : x ∈ G <;> simp [a])
    (fun x => by by_cases a : x ∈ U <;> simp [a])
    (fun x y xy => by
      by_cases a : x ∈ G
      · simp [a,l x a y xy]
      rw [Set.indicator_of_notMem a]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  simpa only [integral_indicator m,integral_indicator n,setIntegral_const,
    smul_eq_mul,mul_one] using e

theorem close_rows (d : IntegrableWords p S) (ps : 0 < σ) (pd : 0 < δ) (pe : 0 < ε) :
    ∃ L : ℕ, ∃ G : Set (Path A), MeasurableSet G ∧ p.μ.real G ≤ ε ∧
      ∀ x ∉ G, ∀ y ∉ G, Bridge.collar L x = Bridge.collar L y →
        CloseRows S (p.fresh (past x)) (p.fresh (past y)) σ δ := by
  have a := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
    (2*Mesh.width E)
  rw [mul_zero] at a
  obtain ⟨t,small,_⟩ := ((a.eventually_lt_const ps).and (eventually_ge_atTop (0:ℝ))).exists
  obtain ⟨R,_,bd⟩ := d.bounded
  let X := Mesh.read S.measurable t
  let s := Mesh.box (key t (0:E)) (side E R t)
  have full (x) : X x ∈ s := by
    apply reaches
    rw [dist_zero_right,mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
    exact bd x
  let f := fun i x => Report.mass (p.fresh (past x)) X i
  have m (i) : Measurable (f i) :=
    ((p.fresh.measurable_coe (X.fibre_m i)).comp past_m).ennreal_toReal
  have b (i x) : f i x ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  let η := δ/(s.card+1)
  have ph : 0 < η := by unfold η; positivity
  obtain ⟨L,G,mg,c,h⟩ := local_list p s f m b pe ph
  refine ⟨L,G,mg,c,fun x hx y hy e f g mf mg bf bg near => ?_⟩
  refine (Forecast.agree X s full ph.le (h x hx y hy e) mf mg bf bg ?_).trans ?_
  · intro z v zv
    apply near
    have u := Mesh.close t (S.Y z)
    rw [show key t (S.Y z) = key t (S.Y v) from zv] at u
    refine ((dist_triangle_right _ _ _).trans (add_le_add u (Mesh.close _ _))).trans ?_
    rw [←add_mul,←two_mul]
    exact le_of_lt small
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) ph.le).trans_eq
      (mul_div_cancel₀ _ (show (s.card:ℝ)+1 ≠ 0 by positivity)))

end Flight

end CutOverlaps.History.Junction
end

/-! A finite set of shifted meshes at every depth. By taking
the zoom factor congruent to one modulo the number of shifts, the same
set of physical translations works at every step. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

namespace Flight

open Mesh Module
variable {q i j M : ℕ} {k l : Fin q} {u t a : ℝ} {x : ℝ}

def Period (q : ℕ) (a : ℝ) : Prop := ∃ m : ℕ, Real.exp a = 1 + q * (m:ℝ)

theorem Period.at_step (p : Period q a) (i : ℕ) : Period q (i*a) := by
  induction i with
  | zero => exact ⟨0,by simp⟩
  | succ i ih =>
    obtain ⟨n,h⟩ := ih
    obtain ⟨m,g⟩ := p
    refine ⟨n+m+q*n*m,?_⟩
    rw [Nat.cast_succ,add_mul,one_mul,Real.exp_add,h,g]
    push_cast
    ring

def margin (q : ℕ) := 1 / (4*q:ℝ)

theorem separated (hk : ∃ n : ℤ, |x + k.val/(q:ℝ) - n| ≤ margin q)
    (hl : ∃ n : ℤ, |x + l.val/(q:ℝ) - n| ≤ margin q) : k = l := by
  have pq : 0 < (q:ℝ) := by exact_mod_cast k.pos
  obtain ⟨n,e⟩ := hk
  obtain ⟨m,g⟩ := hl
  have r : |q*x+(k.val:ℝ) - q*n| ≤ (1:ℝ)/4 := by
    have y := mul_le_mul_of_nonneg_left e pq.le
    rw [show ∀ b : ℝ, q * |b| = |(q:ℝ)*b| by intro b; rw [abs_mul,abs_of_pos pq]] at y
    have p : (q:ℝ) * margin q = 1/4 := by unfold margin; field_simp
    rw [p,mul_sub,mul_add,mul_div_cancel₀ _ pq.ne'] at y
    exact y
  have s : |q*x+(l.val:ℝ) - q*m| ≤ (1:ℝ)/4 := by
    have y := mul_le_mul_of_nonneg_left g pq.le
    rw [show ∀ b : ℝ, q * |b| = |(q:ℝ)*b| by intro b; rw [abs_mul,abs_of_pos pq]] at y
    have p : (q:ℝ) * margin q = 1/4 := by unfold margin; field_simp
    rw [p,mul_sub,mul_add,mul_div_cancel₀ _ pq.ne'] at y
    exact y
  rw [abs_le] at r s
  have z : k.val - (l.val:ℤ) = q * (n-m) := by
    have a : (-1:ℤ) < k.val - (l.val:ℤ) - q*(n-m) ∧
        k.val - (l.val:ℤ) - q*(n-m) < 1 := by
      constructor <;> apply (Int.cast_lt (R := ℝ)).mp <;> push_cast <;> linarith
    omega
  have f : n-m = 0 := by
    by_contra u
    rcases lt_or_gt_of_ne u with t|t
    · have e := mul_le_mul_of_nonneg_left (show n-m ≤ -1 by omega) (Int.natCast_nonneg q)
      rw [mul_neg_one] at e
      omega
    have e := mul_le_mul_of_nonneg_left (show 1 ≤ n-m by omega) (Int.natCast_nonneg q)
    rw [mul_one] at e
    omega
  rw [f,mul_zero] at z
  omega

end Flight

end CutOverlaps.History.Junction
end
