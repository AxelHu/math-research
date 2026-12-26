import CutOverlaps.BorderRigidity

/-! Transfer any almost sure assertion to the positive-density part of either product disintegration. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m i k r : ℕ} {w : Word A n} {B : Set (Path A)}
variable {x y z : Path A} {c d u v : ℝ} {I : Type*}

variable {Q : Path A → Prop}

theorem supported (e : ∀ᵐ x ∂p.μ, Q x) :
    ∀ᵐ x ∂joint p.μ 0, 0 < Touch.h p x → Q x := by
  have r : ∀ᵐ x ∂(joint p.μ 0).withDensity (p.μ.rnDeriv (joint p.μ 0)), Q x := by
    rwa [p.μ.withDensity_rnDeriv_eq _ p.ac]
  filter_upwards [(ae_withDensity_iff (p.μ.measurable_rnDeriv _)).mp r] with x hx u
  exact hx (ENNReal.toReal_pos_iff.mp u).1.ne'

theorem right_to_left (e : ∀ᵐ x ∂p.μ, Q x) :
    ∀ᵐ x ∂p.μ, ∀ᵐ y ∂p.μ, 0 < Touch.h p (splice 0 (x,y)) → Q (splice 0 (x,y)) :=
  Measure.ae_ae_of_ae_prod (ae_of_ae_map (measurable_splice 0).aemeasurable (supported e))

theorem left_to_right (e : ∀ᵐ x ∂p.μ, Q x) :
    ∀ᵐ y ∂p.μ, ∀ᵐ x ∂p.μ, 0 < Touch.h p (splice 0 (x,y)) → Q (splice 0 (x,y)) := by
  let R := fun z : Path A × Path A => 0 < Touch.h p (splice 0 z) → Q (splice 0 z)
  have b : ∀ᵐ u ∂(p.μ.prod p.μ).map Prod.swap, R u := by
    rw [Measure.prod_swap]
    exact ae_of_ae_map (measurable_splice 0).aemeasurable (supported e)
  exact Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable b)

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! The two essential support widths are evaluated on independent original paths. Each integrand only reads the half specified by its argument. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m i k r : ℕ} {w : Word A n} {B : Set (Path A)}
variable {x y z : Path A} {c d u v : ℝ} {I : Type*}

def leftSlice (p : Law A) (B : Set (Path A)) (y : Path A) :=
  p.μ.real {x | splice 0 (x,y) ∈ B}

def rightSlice (p : Law A) (B : Set (Path A)) (x : Path A) :=
  p.μ.real {y | splice 0 (x,y) ∈ B}

def positiveCut (p : Law A) := {x | 0 < Touch.h p x}

def dMinus (p : Law A) := essInf (leftSlice p (positiveCut p)) p.μ
def dPlus (p : Law A) := essInf (rightSlice p (positiveCut p)) p.μ

theorem dMinus_ae (p : Law A) :
    ∀ᵐ y ∂p.μ, dMinus p ≤ leftSlice p (positiveCut p) y :=
  ae_essInf_le ⟨0,eventually_map.mpr (Eventually.of_forall fun _ => measureReal_nonneg)⟩

theorem dPlus_ae (p : Law A) :
    ∀ᵐ x ∂p.μ, dPlus p ≤ rightSlice p (positiveCut p) x :=
  ae_essInf_le ⟨0,eventually_map.mpr (Eventually.of_forall fun _ => measureReal_nonneg)⟩

theorem dMinus_nn (p : Law A) : 0 ≤ dMinus p := by
  have b : ∀ᵐ y ∂p.μ, leftSlice p (positiveCut p) y ≤ 1 :=
    Eventually.of_forall fun _ => measureReal_le_one
  exact le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ b)
    (Eventually.of_forall fun _ => measureReal_nonneg)

theorem left_m (p : Law A) (m : MeasurableSet B) : Measurable (leftSlice p B) :=
  (measurable_measure_prodMk_right ((measurable_splice 0) m)).ennreal_toReal

theorem right_m (p : Law A) (m : MeasurableSet B) : Measurable (rightSlice p B) :=
  (measurable_measure_prodMk_left ((measurable_splice 0) m)).ennreal_toReal

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! The independent cut law is the average of its sections in either coordinate. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m i k r : ℕ} {w : Word A n} {B : Set (Path A)}
variable {x y z : Path A} {c d u v : ℝ} {I : Type*}

theorem left_average (p : Law A) (m : MeasurableSet B) :
    (∫ y, leftSlice p B y ∂p.μ) = (joint p.μ 0).real B := by
  rw [measureReal_def,joint,Measure.map_apply (measurable_splice 0) m,
    Measure.prod_apply_symm (measurable_splice 0 m)]
  exact integral_toReal (measurable_measure_prodMk_right ((measurable_splice 0) m)).aemeasurable
    (ae_of_all _ fun _ => measure_lt_top _ _)

theorem right_average (p : Law A) (m : MeasurableSet B) :
    (∫ x, rightSlice p B x ∂p.μ) = (joint p.μ 0).real B := by
  rw [measureReal_def,joint,Measure.map_apply (measurable_splice 0) m,
    Measure.prod_apply (measurable_splice 0 m)]
  exact integral_toReal (measurable_measure_prodMk_left ((measurable_splice 0) m)).aemeasurable
    (ae_of_all _ fun _ => measure_lt_top _ _)

theorem left_integrable (p : Law A) (m : MeasurableSet B) :
    Integrable (leftSlice p B) p.μ :=
  (integrable_const (1:ℝ)).mono_nonneg (left_m p m).aestronglyMeasurable
    (ae_of_all _ fun _ => measureReal_nonneg) (ae_of_all _ fun _ => measureReal_le_one)

theorem right_integrable (p : Law A) (m : MeasurableSet B) :
    Integrable (rightSlice p B) p.μ :=
  (integrable_const (1:ℝ)).mono_nonneg (right_m p m).aestronglyMeasurable
    (ae_of_all _ fun _ => measureReal_nonneg) (ae_of_all _ fun _ => measureReal_le_one)

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! A uniformly positive past width already forces finitely many positive common states. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m i k r : ℕ} {w : Word A n} {B : Set (Path A)}
variable {x y z : Path A} {c d u v : ℝ} {I : Type*}

theorem hit (live : p.μ B ≠ 0) {Q : Path A → Prop}
    (r : ∀ᵐ x ∂p.μ, Q x) : ∃ x ∈ B, Q x := by
  by_contra! no
  exact live (measure_mono_null (fun x hx => no x hx) (ae_iff.mp r))

theorem contains_state (hs : s ∈ p.active) :
    dMinus p ≤ p.μ.real (p.cell s) := by
  obtain ⟨y,hy,ly,ay,fy⟩ := hit (show p.μ (p.cell s) ≠ 0 from hs)
    ((dMinus_ae p).and (p.agree.and (left_to_right p.agree)))
  refine ly.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [fy] with x hx yes
  have at_cut := hx yes
  have t : CommonStates.Process.cut 0 (splice 0 (x,y)) = (past x,future y) := by
    rw [←sew_of,cut_sew]
  change p.left (CommonStates.Process.cut 0 (splice 0 (x,y))).1 =
    p.right (CommonStates.Process.cut 0 (splice 0 (x,y))).2 at at_cut
  rw [t] at at_cut
  exact at_cut.trans (ay.symm.trans hy)

theorem finite_width (pos : 0 < dMinus p * dPlus p) : p.active.Finite := by
  have a := lt_of_le_of_ne (dMinus_nn p)
    (fun e => pos.ne (by rw [←e,zero_mul]))
  have h := (Report.total p.μ (Report.point p.state_m)).summable.tendsto_atTop_zero
  obtain ⟨k,l⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds a))
  refine (Set.finite_Iio k).subset ?_
  exact fun s hs => lt_of_not_ge fun e => (l s e).not_ge (contains_state hs)

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! A word with full conditional probability in the exterior event first gives many admissible pasts. Stationarity at the far end then yields many such futures. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m i k r : ℕ} {w : Word A n} {B : Set (Path A)}
variable {x y z : Path A} {c d u v : ℝ} {I : Type*}

theorem first_cut (e : captured p w B) :
    ∀ᵐ y ∂p.μ, block 0 n y = w → dMinus p ≤ leftSlice p B (shift n y) := by
  filter_upwards [dMinus_ae p,left_to_right e] with y a k word
  refine a.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [k] with x hx u
  have q := hx u ((Bridge.first_glue x y).1.trans word)
  rw [(Bridge.first_glue x y).2] at q
  exact q

variable [MeasurableSingletonClass A]

theorem far_cut (h : Full p) (e : captured p w B) :
    dPlus p ≤ p.μ.real {y | dMinus p ≤ leftSlice p B y} := by
  have born : p.μ (shift (-(n:ℤ)) ⁻¹' {y | block 0 n y = w}) ≠ 0 := by
    rw [(p.moves_back n).measure_preimage (Bridge.letters_m w).nullMeasurableSet]
    exact word_pos h w
  have f := (p.moves_back n).quasiMeasurePreserving.ae (first_cut e)
  obtain ⟨x,hx,a,k⟩ := hit born ((dPlus_ae p).and (right_to_left f))
  refine a.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [k] with y hy u
  have q := hy u ((Bridge.final_glue x y n).1.trans hx)
  simpa only [leftSlice,(Bridge.final_glue x y n).2] using q

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! Every full exterior set for a positive word covers at least the product of the two support widths. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m i k r : ℕ} {w : Word A n} {B : Set (Path A)}
variable {x y z : Path A} {c d u v : ℝ} {I : Type*}

variable [MeasurableSingletonClass A]

theorem area (h : Full p) (m : MeasurableSet B) (e : captured p w B) :
    dMinus p * dPlus p ≤ (joint p.μ 0).real B := by
  let T := {y | dMinus p ≤ leftSlice p B y}
  have mt : MeasurableSet T := measurableSet_le measurable_const (left_m p m)
  have bound : T.indicator (fun _ => dMinus p) ≤ leftSlice p B := by
    intro y
    by_cases t : y ∈ T
    · rw [indicator_of_mem t]
      exact t
    rw [indicator_of_notMem t]
    exact measureReal_nonneg
  have j := integral_mono ((integrable_const _).indicator mt) (left_integrable p m) bound
  rw [integral_indicator mt,setIntegral_const,smul_eq_mul,mul_comm, left_average p m] at j
  exact (mul_le_mul_of_nonneg_left (far_cut h e) (dMinus_nn p)).trans j

theorem width_budget (h : Full p) (pos : 0 < dMinus p * dPlus p) (n : ℕ) :
    budget p n (dMinus p * dPlus p)⁻¹ := by
  intro w B m e
  exact (inv_mul_cancel₀ pos.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left (area h m e) (inv_pos.mpr pos).le)

theorem width_sparse (h : Full p) (pos : 0 < dMinus p * dPlus p) :
    sparse p := by
  intro b _
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (dMinus p * dPlus p)⁻¹
    (show (1:ℝ) < 2 from one_lt_two)
  exact ⟨r,_,(inv_pos.mpr pos).le,hr,width_budget h pos _⟩

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! Exact map rigidity with positive essential widths, directly from the original law. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {d : A → E ≃ᵃ[ℝ] E} {α β : E} {a b : List A}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E] {S : Similarities A E}

variable {P : Family p g.system.Y g.system.f}

variable {I J : Type*} {K : I → Word A n} {F : J → Word A m}

variable {r : ℕ} {c : ℝ}

theorem of_widths (h : Full p) (a : Spans g) (pos : 0 < dMinus p * dPlus p)
    (P : Family p g.system.Y g.system.f) :
    g.system.rate P = g.system.speed p (join P) ↔
      ∀ u v, blind g.f (join P) u v → blind g.f (meet P) u v :=
  rigid_of_sparse h a (finite_width pos) (width_sparse h pos) P

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! Truncating at a positive threshold on the original law controls arbitrary measurable events, with an additive error measured under the actual law. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m i k r : ℕ} {w : Word A n} {B : Set (Path A)}
variable {x y z : Path A} {c d u v : ℝ} {I : Type*}

def excess (p : Law A) (c : ℝ) := p.μ.real {x | c < Touch.h p x}

theorem excess_nn (p : Law A) (c : ℝ) : 0 ≤ excess p c := measureReal_nonneg

theorem truncate (p : Law A) (hc : 0 ≤ c) (m : MeasurableSet B) :
    p.μ.real B ≤ c * (joint p.μ 0).real B + excess p c := by
  let L := B ∩ {x | Touch.h p x ≤ c}
  have mm : MeasurableSet L :=
    m.inter (measurableSet_le (p.μ.measurable_rnDeriv _).ennreal_toReal measurable_const)
  have low : p.μ.real L ≤ c * (joint p.μ 0).real L := by
    have j : ∫ x in L, Touch.h p x ∂joint p.μ 0 ≤ ∫ _ in L, c ∂joint p.μ 0 :=
      setIntegral_mono_on Measure.integrable_toReal_rnDeriv.integrableOn
        (integrable_const _) mm (fun _ h => h.2)
    unfold Touch.h at j
    rw [Measure.setIntegral_toReal_rnDeriv p.ac,setIntegral_const,smul_eq_mul,mul_comm] at j
    exact j
  have cover : B ⊆ L ∪ {x | c < Touch.h p x} :=
    fun x hx => (le_or_gt (Touch.h p x) c).imp_left fun h => ⟨hx,h⟩
  exact (measureReal_mono cover).trans ((measureReal_union_le _ _).trans
    (add_le_add (low.trans (mul_le_mul_of_nonneg_left
      (measureReal_mono inter_subset_left) hc)) le_rfl))

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! The second truncation is at the far end of a fixed word. The exterior event may be arbitrary. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m i k r : ℕ} {w : Word A n} {B : Set (Path A)}
variable {x y z : Path A} {c d u v : ℝ} {I : Type*}

variable [MeasurableSingletonClass A]

def meeting (w : Word A n) (B : Set (Path A)) :=
  {x | Bridge.exterior n x ∈ B ∧ block 0 n x = w}

theorem meeting_m (w : Word A n) (m : MeasurableSet B) : MeasurableSet (meeting w B) :=
  ((Bridge.exterior_m n) m).inter (Bridge.letters_m w)

theorem at_end (p : Law A) (hc : 0 ≤ c) (w : Word A n) (m : MeasurableSet B) (x : Path A) :
    rightSlice p (meeting w B) x ≤
      c * (Bridge.mass p w * rightSlice p B x) + excess p c := by
  let T := {y | splice 0 (x,y) ∈ meeting w B}
  have mt : MeasurableSet T :=
    ((measurable_splice 0) (meeting_m w m)).preimage (measurable_const.prodMk measurable_id)
  let U := shift (-(n:ℤ)) ⁻¹' T
  have mu : MeasurableSet U := measurable_shift _ mt
  have eq : splice 0 ⁻¹' U =
      (shift (-(n:ℤ)) ⁻¹' {z | block 0 n z = w}) ×ˢ {y | splice 0 (x,y) ∈ B} := by
    ext ⟨a,b⟩
    simp only [U,T,meeting,mem_preimage,mem_setOf_eq,mem_prod,
      (Bridge.first_glue (n:=n) x (shift (-(n:ℤ)) (splice 0 (a,b)))).1,(Bridge.first_glue (n:=n) x (shift (-(n:ℤ)) (splice 0 (a,b)))).2,
      (Bridge.final_glue a b n).1,(Bridge.final_glue a b n).2]
    exact and_comm
  have q : (joint p.μ 0).real U = Bridge.mass p w * rightSlice p B x := by
    rw [measureReal_def,joint,Measure.map_apply (measurable_splice _) mu,eq,Measure.prod_prod,
      (p.moves_back n).measure_preimage (Bridge.letters_m w).nullMeasurableSet,ENNReal.toReal_mul]
    rfl
  have r := truncate p hc mu
  rw [q,show p.μ.real U = p.μ.real T from
    (p.moves_back n).measureReal_preimage mt.nullMeasurableSet] at r
  exact r

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! A two-cut bound for a possibly unbounded density. Only the first additive error is magnified at the other cut. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m i k r : ℕ} {w : Word A n} {B : Set (Path A)}
variable {x y z : Path A} {c d u v : ℝ} {I : Type*}

variable [MeasurableSingletonClass A]

theorem middle (p : Law A) (hc : 0 ≤ c) (w : Word A n) (m : MeasurableSet B) :
    (joint p.μ 0).real (meeting w B) ≤
      c * (Bridge.mass p w * (joint p.μ 0).real B) + excess p c := by
  have upper := ((right_integrable p m).const_mul (Bridge.mass p w)).const_mul c
  have j := integral_mono (right_integrable p (meeting_m w m))
    (upper.add (integrable_const (excess p c))) (at_end p hc w m)
  rw [right_average p (meeting_m w m)] at j
  refine j.trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add upper (integrable_const _),integral_const_mul,integral_const_mul,
    right_average p m,integral_const,probReal_univ,one_smul]

theorem double (hc : 0 ≤ c) (m : MeasurableSet B) (e : captured p w B) :
    Bridge.mass p w ≤ c^2 * Bridge.mass p w * (joint p.μ 0).real B +
      (1+c) * excess p c := by
  have j : Bridge.mass p w ≤ p.μ.real (meeting w B) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [e] with x hx u
    exact ⟨hx u,u⟩
  refine j.trans ((truncate p hc (meeting_m w m)).trans ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_left (middle p hc w m) hc) le_rfl).trans_eq ?_
  ring

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! A threshold whose two errors use less than half of every word's mass gives a common exterior budget. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m i k r : ℕ} {w : Word A n} {B : Set (Path A)}
variable {x y z : Path A} {c d u v : ℝ} {I : Type*}

variable [MeasurableSingletonClass A]

theorem half (hc : 0 ≤ c)
    (small : ∀ w : Word A n, 2 * (1+c) * excess p c < Bridge.mass p w) :
    budget p n (2*c^2) := by
  intro w B m e
  have a := small w
  have z : 0 < Bridge.mass p w :=
    (mul_nonneg (by positivity) (excess_nn _ _)).trans_lt a
  apply (mul_le_mul_iff_right₀ z).mp
  linarith only [a,double hc m e]

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! Use high integer moments under the product law to control the excess under the actual law. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m i k r : ℕ} {w : Word A n} {B : Set (Path A)}
variable {x y z : Path A} {c d u v : ℝ} {I : Type*}

def allMoments (p : Law A) := ∀ k : ℕ, 0 < k →
  Integrable (fun x => Touch.h p x ^ k) (joint p.μ 0)

def actualMoment (p : Law A) (k : ℕ) := ∫ x, Touch.h p x ^ k ∂p.μ

theorem actual_integrable (all : allMoments p) (k : ℕ) :
    Integrable (fun x => Touch.h p x ^ k) p.μ := by
  have h := all (k+1) (Nat.succ_pos k)
  have e := (integrable_withDensity_iff_integrable_smul'
    (p.μ.measurable_rnDeriv (joint p.μ 0)) (p.μ.rnDeriv_lt_top (joint p.μ 0))
    (g:=fun x => Touch.h p x ^ k))
  rw [p.μ.withDensity_rnDeriv_eq _ p.ac] at e
  apply e.mpr
  simpa only [pow_succ',Touch.h,smul_eq_mul] using h

theorem actual_nn (p : Law A) (k : ℕ) : 0 ≤ actualMoment p k :=
  integral_nonneg fun _ => pow_nonneg ENNReal.toReal_nonneg _

theorem decay (all : allMoments p) (k : ℕ) (hc : 0 ≤ c) :
    c^k * excess p c ≤ actualMoment p k := by
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => pow_nonneg ENNReal.toReal_nonneg k) (actual_integrable all k) (c^k))
  exact mul_le_mul_of_nonneg_left
    (measureReal_mono fun _ e => pow_le_pow_left₀ hc (le_of_lt e) _) (pow_nonneg hc _)

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! The second moment suffices for finiteness of the state table; no such finiteness needs to be supplied separately. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m i k r : ℕ} {w : Word A n} {B : Set (Path A)}
variable {x y z : Path A} {c d u v : ℝ} {I : Type*}

theorem finite_moment (all : allMoments p) : p.active.Finite := by
  have b := Touch.moment p (u:=2) le_rfl
  norm_num at b
  have h := ofReal_integral_eq_lintegral_ofReal (all 2 (by decide))
    (ae_of_all _ (fun _ => sq_nonneg _))
  have l : (∫⁻ x, (p.μ.rnDeriv (joint p.μ 0) x)^2 ∂joint p.μ 0) ≠ ∞ := by
    have e : (∫⁻ x, (p.μ.rnDeriv (joint p.μ 0) x)^2 ∂joint p.μ 0) =
        ∫⁻ x, ENNReal.ofReal (Touch.h p x ^ 2) ∂joint p.μ 0 := by
      apply lintegral_congr_ae
      filter_upwards [p.μ.rnDeriv_lt_top (joint p.μ 0)] with x hx
      rw [Touch.h,ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hx.ne]
    rw [e,←h]
    exact ENNReal.ofReal_ne_top
  by_contra no
  rw [Measure.count_apply_infinite no] at b
  exact l (top_le_iff.mp b)

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! At threshold 2ʳ, a moment of order k with 2ᵏ ≥ 4B³ makes both errors negligible against a lower probability B⁻⁽³ʳ⁺¹⁾. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m i k r : ℕ} {w : Word A n} {B : Set (Path A)}
variable {x y z : Path A} {c d u v : ℝ} {I : Type*}

theorem dominates {b m e : ℝ} (hb : 0 < b)
    (high : 4*b^3 ≤ 2^k) (big : 4*b*m < 2^r) (two : (2:ℝ) < 2^r)
    (nn : 0 ≤ e) (decay : (2^r)^k * e ≤ m) :
    2 * (1+2^r) * e < (b^(3*r+1))⁻¹ := by
  have pc : (0:ℝ) < 2^r := by positivity
  have a : 4*b*((2^r)^k * e) < 2^r :=
    (mul_le_mul_of_nonneg_left decay (by positivity : 0 ≤ 4*b)).trans_lt big
  have l : 2 * (1+2^r) * e ≤ 4 * 2^r * e :=
    mul_le_mul_of_nonneg_right (by linarith only [two]) nn
  refine l.trans_lt ?_
  apply (mul_lt_mul_iff_left₀ (pow_pos hb (3*r+1))).mp
  rw [inv_mul_cancel₀ (pow_pos hb _).ne']
  apply (mul_lt_mul_iff_right₀ (pow_pos pc k)).mp
  calc
    (2^r)^k * (4 * 2^r * e * b^(3*r+1)) = (4*b*((2^r)^k * e)) * (2^r*(b^3)^r) := by
      rw [pow_succ,pow_mul b]
      ring
    _ < 2^r * (2^r*(b^3)^r) := mul_lt_mul_of_pos_right a (by positivity)
    _ = (4*b^3)^r := by
      rw [mul_pow,show (4:ℝ) = 2*2 by norm_num,mul_pow]
      ring
    _ ≤ (2^k)^r := pow_le_pow_left₀ (by positivity) high r
    _ = (2^r)^k*1 := by rw [←pow_mul,←pow_mul,Nat.mul_comm,mul_one]

theorem room (two : (2:ℝ) < 2^r) : (2:ℝ) * (2^r)^2 < 2^(3*r) := by
  rw [Nat.mul_comm,pow_mul,show (3:ℕ) = 2+1 by rfl,pow_succ,mul_comm]
  exact mul_lt_mul_of_pos_left two (by positivity)

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! An exponential lower bound on the actual word probabilities implies full support and controls all lengths used by the repetition. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m i k r : ℕ} {w : Word A n} {B : Set (Path A)}
variable {x y z : Path A} {c d u v : ℝ} {I : Type*}

def exponential (p : Law A) := ∃ C : ℝ, ∀ n : ℕ, ∀ w : Word A n,
  Real.exp (-(C*n)) ≤ Bridge.mass p w

theorem full_exponential (f : exponential p) : Full p := by
  obtain ⟨C,low⟩ := f
  intro v
  have b := (Real.exp_pos _).trans_le (low v.length v.get)
  have q : {x | chunk v.length x = v} = {x | block 0 v.length x = v.get} := by
    ext x
    rw [mem_setOf_eq,mem_setOf_eq,←Scheme.letters,←List.ofFn_injective.eq_iff,List.ofFn_get]
  rw [q]
  exact (ENNReal.toReal_pos_iff.mp b).1.ne'

theorem exp_word (C : ℝ) (n k : ℕ) :
    (Real.exp (C*n)^k)⁻¹ = Real.exp (-(C*((k*n:ℕ):ℝ))) := by
  rw [←Real.exp_nat_mul,←Real.exp_neg,Nat.cast_mul]
  congr 1
  ring

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! Choosing one high moment after fixing the base length suffices. The required moment order need not work simultaneously for every length. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {n m i k r : ℕ} {w : Word A n} {B : Set (Path A)}
variable {x y z : Path A} {c d u v : ℝ} {I : Type*}

variable [MeasurableSingletonClass A]

theorem moment_sparse (all : allMoments p) (low : exponential p) :
    sparse p := by
  obtain ⟨C,f⟩ := low
  intro n _
  let b := Real.exp (C*n)
  have hb : 0 < b := Real.exp_pos _
  obtain ⟨k,high⟩ := pow_unbounded_of_one_lt (4*b^3) (show (1:ℝ) < 2 from one_lt_two)
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (max 2 (4*b*actualMoment p k))
    (show (1:ℝ) < 2 from one_lt_two)
  have two := (le_max_left _ _).trans_lt hr
  have big := (le_max_right _ _).trans_lt hr
  refine ⟨3*r,2*(2^r)^2,by positivity,room two,half (by positivity) ?_⟩
  intro w
  have d := dominates hb high.le big two (excess_nn p _) (decay all k (by positivity))
  rw [show b = Real.exp (C*n) from rfl,exp_word] at d
  exact d.trans_le (f _ w)

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! Both versions of the rigidity proposition. Only integer orders of the finite moments are needed. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {d : A → E ≃ᵃ[ℝ] E} {α β : E} {a b : List A}

variable [Fintype A] [Nonempty A] [FiniteDimensional ℝ E]

variable [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E] {S : Similarities A E}

variable {P : Family p g.system.Y g.system.f}

variable {I J : Type*} {K : I → Word A n} {F : J → Word A m}

variable {r : ℕ} {c : ℝ}

theorem of_moments (a : Spans g) (all : allMoments p) (low : exponential p)
    (P : Family p g.system.Y g.system.f) :
    g.system.rate P = g.system.speed p (join P) ↔
      ∀ u v, blind g.f (join P) u v → blind g.f (meet P) u v :=
  rigid_of_sparse (full_exponential low) a (finite_moment all) (moment_sparse all low) P

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem all_orders
    (good : ∀ u : ℝ≥0∞, 1 ≤ u → u ≠ ∞ → MemLp (Touch.h p) u (joint p.μ 0)) :
    allMoments p := by
  intro k pos
  have m := (good k (by exact_mod_cast pos) (ENNReal.natCast_ne_top _)).integrable_norm_pow pos.ne'
  simpa only [Real.norm_eq_abs,Touch.h,abs_of_nonneg ENNReal.toReal_nonneg] using m

theorem of_all_orders (a : Spans g)
    (good : ∀ u : ℝ≥0∞, 1 ≤ u → u ≠ ∞ → MemLp (Touch.h p) u (joint p.μ 0))
    (low : exponential p) (P : Family p g.system.Y g.system.f) :
    g.system.rate P = g.system.speed p (join P) ↔
      ∀ u v, blind g.f (join P) u v → blind g.f (meet P) u v :=
  of_moments a (all_orders good) low P

end CutOverlaps.History.Junction.Cost.Sharp
end
