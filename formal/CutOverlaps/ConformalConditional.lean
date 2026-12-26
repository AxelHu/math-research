import CutOverlaps.ConformalRatioCost
import CutOverlaps.GroupGainCondition

/-! The two spellings use the same independent middle and right words. Only the first spelling has an additional old draw on the left. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MobiusOverlaps.Cuts Filter Topology
variable {Ω : Set E} {f : A → Lift E} {o : E}
namespace Pulse
open Motion Phase Cells Dictionary
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {x y z : E} {j n m b l N : ℕ}

abbrev Inner (A : Type*) (b m : ℕ) := (Word A m × Word A b) × Word A m
abbrev Outer (A : Type*) (b n : ℕ) := (Word A b × Word A b) × Word A n

abbrev full (b n m : ℕ) := (b+n)+(b+(b+m))

def shared (R B : Word A b) (U : Word A m) := Fin.append B (Fin.append R U)

def plain (P R : Word A b) (i : Word A n) (t : Inner A b m) : Word A (full b n m) :=
  Fin.append (Fin.append P i) (shared R t.1.2 t.2)

def extra (P R : Word A b) (i : Word A n) (t : Inner A b m) : Word A (m+full b n m) :=
  Fin.append t.1.1 (plain P R i t)

theorem first_plain (P R : Word A b) (i : Word A n) (t : Inner A b m) :
    head b (plain P R i t) = head b P := by
  unfold plain full
  rw [head_join _ _ (Nat.le_add_right ..),head_join _ _ le_rfl]

theorem last_plain (P R : Word A b) (i : Word A n) (t : Inner A b m) (h : b ≤ m) :
    endcap b (plain P R i t) = endcap b t.2 := by
  unfold plain shared full
  rw [endcap_join _ _ (Nat.le_add_right b (b+m)),
    endcap_join _ _ (Nat.le_add_right b m),endcap_join _ _ h]

theorem first_extra (P R : Word A b) (i : Word A n) (t : Inner A b m) (h : b ≤ m) :
    head b (extra P R i t) = head b t.1.1 := head_join _ _ h

theorem last_extra (P R : Word A b) (i : Word A n) (t : Inner A b m) (h : b ≤ m) :
    endcap b (extra P R i t) = endcap b t.2 := by
  rw [extra,endcap_join _ _ (by unfold full; omega),last_plain _ _ _ _ h]

theorem plain_eq (f : A → Lift E) (P R : Word A b) (i : Word A n) (t : Inner A b m) :
    word f (plain P R i t) = word f (Fin.append P i) * word f (shared R t.1.2 t.2) :=
  joined ..

theorem last_eq (f : A → Lift E) (P R : Word A b) (i : Word A n) (t : Inner A b m) :
    word f (plain P R i t) =
    word f (Fin.append (Fin.append P i) (Fin.append t.1.2 R)) * word f t.2 := by
  unfold plain shared full
  simp only [joined,mul_assoc]

theorem last_eq_extra (f : A → Lift E) (P R : Word A b) (i : Word A n) (t : Inner A b m) :
    word f (extra P R i t) =
    word f (Fin.append t.1.1 (Fin.append (Fin.append P i) (Fin.append t.1.2 R))) * word f t.2 := by
  unfold extra plain shared full
  simp only [joined,mul_assoc]

end Pulse

end CutOverlaps.Lorentz
end

/-! A hidden right-hand factor is still visible after disclosing the first draw. Its entropy may therefore be added to the entropy of a quotient observed from the pair. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory
open Cells Dictionary
namespace Pulse
variable {Y X Z : Type*} [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace Z]

variable (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]

variable [MeasurableSingletonClass X] [Finite X] {u v : ℝ}

def divulge (X : Type*) [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    (R : Cells Y) : Cells (X × Y) := both (label id) R

theorem reveals (G : Cells X) (R : Cells Y) :
    (divulge X R).refines (both G R) := by
  intro t w h
  exact ⟨show w.1 ∈ G.atPoint t.1 from (show w.1 = t.1 from h.1).symm ▸ G.mem t.1,h.2⟩

theorem retain (G : Cells X) (R V : Cells Y) (A : Cells (X × Y))
    (decode : cost (μ.prod ν) (V.read measurable_snd) ((divulge X R).pair A) ≤ v) :
    cost ν V R ≤ cost (μ.prod ν) A (both G R) + v := by
  rw [←cost_last μ ν _ _ (label id)]
  exact (comparison _ _ A _).trans
    (add_le_add (entropy_mono _ MeasurableSet.univ _ (reveals G R)) decode)

theorem retention (G T : Cells X) (R V : Cells Y) (A B : Cells (X × Y))
    (observe : cost (μ.prod ν) (T.read measurable_fst) ((both G R).pair (A.pair B)) ≤ u)
    (decode : cost (μ.prod ν) (V.read measurable_snd) ((divulge X R).pair B) ≤ v) :
    cost μ T G + cost ν V R ≤ cost (μ.prod ν) A (both G R) +
      cost (μ.prod ν) B (both G R) + (u+v) := by
  let D := both G R
  let Z := T.read (measurable_fst (β := Y))
  have seen : (divulge X R).refines (D.pair Z) := by
    apply (reveals G R).pair
    exact (reveals T R).trans (fst _ _)
  have right : cost ν V R ≤ cost (μ.prod ν) (A.pair B) (D.pair Z) + v := by
    rw [←cost_last μ ν _ _ (label id)]
    exact (comparison _ _ B _).trans (add_le_add ((entropy_mono _ MeasurableSet.univ _ seen).trans
      (Shared.monotone _ (snd _ _) _)) decode)
  have h := balance (μ.prod ν) univ Z D (A.pair B)
  rw [←cost_first μ ν T G R]
  unfold cost at *
  linarith only [h,right,observe,Shared.pair (μ.prod ν) A B D]

end Pulse

end CutOverlaps.Lorentz
end

/-! Uniformity in both word lengths: no dimension or law of the hidden string is fixed when choosing the constants. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology
namespace Pulse
variable {Ω : Set E} {f : A → Lift E} {o x y z : E} {j n m b l : ℕ}
open Motion Phase
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {a δ β : ℝ} {u D : ℕ}
variable [FiniteDimensional ℝ E]
variable {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
variable {γ κ : ℝ} {k N : ℕ}

open GroupGain.Prefix Continuations
variable {η : ℝ}

open Cells Dictionary Dictionary.MetricCode

variable {r J L ρ : ℝ} {p : Process A} {q : Core Ω f} {e : OrthonormalBasis ι ℝ E}

open scoped GroupGain

variable [Nonempty ι]

theorem uniform (q : Core Ω f) (ho : o ∈ Ω)
    (span : hull (range (Core.point f o)) = ⊤)
    (moves : ¬ ∃ v : Option E, ∀ i, (f i).act v = v)
    (e : OrthonormalBasis ι ℝ E) (p : Process A) (hp : p.Positive)
    (pe : 0 < η) (ue : η < rank ι) :
    ∃ (n : ℕ) (J L U : ℝ) (C : ℕ), 0 ≤ L ∧
      ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, C*(N+1) ≤ b → ∀ m : ℕ,
        Excess (Y := Word A m) q e p ((rank ι:ℝ)-2*η) J L U n b N := by
  obtain ⟨n,a,ha,offer⟩ := options q ho span moves ι
  have hz := q.member ho (Classical.arbitrary (Path A))
  obtain ⟨r,J,L,C,pr,pl,late⟩ := debit q hz p hp e offer ha pe ue
  obtain ⟨U,cover⟩ := reveal pr E
  refine ⟨n,J,L,U+toll ι,C,pl,?_⟩
  filter_upwards [late] with N h
  intro b hb m
  exact Debit.undo (h b hb) pl (fun μ _ S R => cover μ S R)

end Pulse

end CutOverlaps.Lorentz
end

/-! Disclose the independent outer draw and keep arbitrary labels on the remaining coordinates. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory
open Cells Dictionary
namespace Pulse
variable {Y X Z : Type*} [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace Z]

variable (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]

variable [MeasurableSingletonClass X] [Finite X] {u v : ℝ}

variable [MeasurableSingletonClass Y] [Finite Y]

theorem own_label (R : Cells Y) : label R.atPoint = R := by
  apply Cells.ext
  intro x
  ext y
  refine ⟨fun h => ?_, fun h => R.stable h⟩
  rw [←show R.atPoint y = R.atPoint x from h]
  exact R.mem y

def portion (x : X) (T : Cells (X × Y)) : Cells Y :=
  T.read (show Measurable (fun y => (x,y)) from measurable_const.prodMk measurable_id)

theorem average_value (T : Cells (X × Y)) :
    cost (μ.prod ν) T (label Prod.fst) = ∫ x, value ν (portion x T) ∂μ := by
  rw [←own_label T]
  exact GroupGain.conditional_cost μ ν T.atPoint

theorem average (R : Cells Y) (T : Cells (X × Y)) :
    cost (μ.prod ν) T (divulge X R) = ∫ x, cost ν (portion x T) R ∂μ := by
  have h := Shared.chain (μ.prod ν) (R.read measurable_snd) T (label Prod.fst)
  change cost (μ.prod ν) _ (label Prod.fst) =
    cost (μ.prod ν) _ (label Prod.fst) + cost (μ.prod ν) T (divulge X R) at h
  rw [average_value,average_value] at h
  rw [eq_sub_of_add_eq' h.symm,←integral_sub Integrable.of_finite Integrable.of_finite]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact (equation ν (portion x T) R).symm

end Pulse

end CutOverlaps.Lorentz
end

/-! Concatenating finite-word laws preserves their realization by a bounded number of independent cuts of the original process. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts
open Step Dictionary.MetricCode.Independent
namespace Pulse
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
variable {p : Process A} {k l n m b : ℕ}
open scoped GroupGain

def Certified (p : Process A) (k : ℕ) (μ : Measure (Word A m)) :=
  ∃ ν, Woven p k ν ∧ ν.map (block 0 m) = μ

def append (z : Word A m × Word A n) := Fin.append z.1 z.2

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] in
theorem append_cut (m n : ℕ) (x y : Path A) :
    block 0 (m+n) (joinAt m (x,y)) = Fin.append (block 0 m x) (block 0 n y) := by
  rw [segment,front_block]
  congr 1
  funext i
  simpa only [MobiusOverlaps.Cuts.block,Nat.cast_zero,zero_add,MobiusOverlaps.Cuts.shift,
    add_comm] using fresh_tail m x y i.val (Int.natCast_nonneg i.val)

omit [MeasurableSingletonClass A] [Fintype A] in
theorem Certified.prob {μ : Measure (Word A m)} (h : Certified p k μ) :
    IsProbabilityMeasure μ := by
  obtain ⟨ν,u,rfl⟩ := h
  haveI := u.prob
  exact Measure.isProbabilityMeasure_map (measurable_block _ _).aemeasurable

omit [MeasurableSingletonClass A] [Fintype A] in
theorem Certified.source (p : Process A) (m : ℕ) :
    Certified p k (Angles.marginal p m) :=
  ⟨p.law,.source _,rfl⟩

omit [MeasurableSingletonClass A] [Fintype A] in
theorem Certified.mono {μ : Measure (Word A m)} (h : Certified p k μ) (le : k ≤ l) :
    Certified p l μ := by
  obtain ⟨ν,u,rfl⟩ := h
  exact ⟨ν,u.mono le,rfl⟩

theorem Certified.join {μ : Measure (Word A m)} {ρ : Measure (Word A n)}
    (h : Certified p k μ) (j : Certified p k ρ) :
    Certified p (k+1) ((μ.prod ρ).map append) := by
  obtain ⟨ν,u,rfl⟩ := h
  obtain ⟨π,v,rfl⟩ := j
  haveI := u.prob
  haveI := v.prob
  refine ⟨glue m ν π,.join m u v,?_⟩
  rw [glue,Measure.map_map (measurable_block _ _) (measurable_joinAt _),
    Measure.map_prod_map _ _ (measurable_block _ _) (measurable_block _ _),
    Measure.map_map (measurable_of_finite _) ((measurable_block _ _).prodMap
      (measurable_block _ _))]
  exact congrArg (fun g => (ν.prod π).map g) (funext fun z => append_cut m n z.1 z.2)

end Pulse

end CutOverlaps.Lorentz
end

/-! Choose the outer buffer long enough both for the information experiment and for the common image precision. The bound holds for every resolution. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MobiusOverlaps.Cuts Filter Topology
variable {Ω : Set E} {f : A → Lift E} {o : E}
namespace Pulse
open Motion Phase Cells Dictionary
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {x y z : E} {j n m b l N : ℕ}

open Components MeasureTheory
variable {q : Core Ω f} [FiniteDimensional ℝ E]

structure Sharp (q : Core Ω f) (b N : ℕ) : Prop where
  narrow : q.error b ≤ period (2*N)
  small : q.c.speed * q.error b ≤ period N

omit [FiniteDimensional ℝ E] in
theorem sharp (q : Core Ω f) (D : ℕ) :
    ∃ C : ℕ, D ≤ C ∧ 0 < C ∧ ∀ N, Sharp q (C*(N+1)) N := by
  have a := q.small.eventually
    (gt_mem_nhds (lt_min zero_lt_one (inv_pos.mpr q.c.speed_pos)))
  have p := tendsto_pow_atTop_nhds_zero_of_lt_one q.c.ratio_pos.le q.c.ratio_lt
  obtain ⟨C,hd,pc,hc,rr⟩ := ((eventually_ge_atTop D).and ((eventually_gt_atTop 0).and
    (a.and (p.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<(1/2)^2)))))).exists
  obtain ⟨l,r⟩ := lt_min_iff.mp hc
  have rs : q.c.speed * q.error C ≤ 1 := by
    rw [mul_comm]
    rw [←one_div] at r
    exact ((lt_div_iff₀ q.c.speed_pos).mp r).le
  refine ⟨C,hd,pc,?_⟩
  intro N
  have e : q.error (C*(N+1)) = q.error C * (q.c.ratio^C)^N := by
    unfold Core.error
    rw [pow_mul,pow_succ]
    ring
  have g : (q.c.ratio^C)^N ≤ period (2*N) := by
    rw [period,tolerance_nat,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg q.c.ratio_pos.le _) rr.le _
  have y := pow_nonneg (pow_nonneg q.c.ratio_pos.le C) N
  constructor
  · rw [e]
    exact (mul_le_of_le_one_left y l.le).trans g
  rw [e,←mul_assoc]
  exact (mul_le_of_le_one_left y rs).trans (g.trans (thinner (by omega)))

theorem Sharp.shift (d : Sharp q b N) (P : Word A m) (hx : x ∈ q.I)
    (hy : y ∈ q.I) (h : dist x y ≤ q.error b) :
    dist ((word f P).motion x) ((word f P).motion y) ≤ period N := by
  have r := q.c.motion_lipschitz _ (insideU q P) hy hx
  rw [←dist_eq_norm] at r
  exact r.trans ((mul_le_mul_of_nonneg_left h q.c.speed_pos.le).trans d.small)

end Pulse

end CutOverlaps.Lorentz
end

/-! Compose realizable finite block functions on an independent product and allow measure-preserving rearrangement of the factors. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts
open Step Dictionary.MetricCode.Independent
namespace Pulse
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
variable {p : Process A} {k l n m b : ℕ}
open scoped GroupGain

variable {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]
variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]

def Built (p : Process A) (k : ℕ) (μ : Measure X) (u : X → Word A m) :=
  Certified p k (μ.map u)

variable {μ : Measure X} {ν : Measure Y} {u : X → Word A m} {v : Y → Word A n}

omit [Finite X] [MeasurableSingletonClass X] [Finite Y] [MeasurableSingletonClass Y]
  [Fintype A] [MeasurableSingletonClass A] in
theorem Built.mono (h : Built p k μ u) (le : k ≤ l) : Built p l μ u := Certified.mono h le

omit [Finite X] [MeasurableSingletonClass X] [Fintype A] [MeasurableSingletonClass A] in
theorem Built.pull (h : Built p k ν v) {r : X → Y} (mp : MeasurePreserving r μ ν) :
    Built p k μ (fun x => v (r x)) := by
  unfold Built at *
  rw [show (fun x => v (r x)) = v ∘ r by rfl,←Measure.map_map
    (measurable_of_finite _) mp.measurable,mp.map_eq]
  exact h

theorem Built.concat [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Built p k μ u) (j : Built p k ν v) :
    Built p (k+1) (μ.prod ν) (fun z => Fin.append (u z.1) (v z.2)) := by
  have a := Certified.join h j
  rw [Measure.map_prod_map _ _ (measurable_of_finite _) (measurable_of_finite _),
    Measure.map_map (measurable_of_finite _) ((measurable_of_finite _).prodMap
      (measurable_of_finite _))] at a
  exact a

omit [Fintype A] [MeasurableSingletonClass A] in
theorem Certified.built {η : Measure (Word A m)} (h : Certified p k η) :
    Built p k η id := by
  unfold Built
  rw [Measure.map_id]
  exact h

end Pulse

end CutOverlaps.Lorentz
end

/-! One precision allowance covers changing the derivative basepoint, recovering a quotient, and inverting a known left multiplier. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MobiusOverlaps.Cuts Filter Topology
variable {Ω : Set E} {f : A → Lift E} {o : E}
namespace Pulse
open Motion Phase Cells Dictionary
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {x y z : E} {j n m b l N : ℕ}

open Components MeasureTheory
variable {q : Core Ω f} [FiniteDimensional ℝ E]

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]

def penalty (ι : Type*) [Fintype ι] :=
  max 0 (Natural.fee (Entries ι) (2 * quant ι + 6))

theorem penalty_nn (ι : Type*) [Fintype ι] : 0 ≤ penalty ι := le_max_left ..

omit [LinearOrder ι] [FiniteDimensional ℝ E] in
theorem resolve (e : OrthonormalBasis ι ℝ E) (μ : Measure X) [IsProbabilityMeasure μ]
    {g : X → Motion E} {R : Cells X} (h : ∀ x y, y ∈ R.atPoint x →
      dist (g x) (g y) ≤ (2 * Motion.factor ι + 6) * period N) :
    cost μ (record e N g) R ≤ penalty ι := by
  haveI := nonempty_of_isProbabilityMeasure μ
  have a := record_price e μ MeasurableSet.univ N (2*quant ι+6) (g := g) (Y := R)
    (fun x _ y _ hy => by push_cast; rw [quant_eq]; exact h x y hy)
  rw [probReal_univ,one_mul] at a
  exact a.trans (le_max_right ..)

omit [LinearOrder ι] [FiniteDimensional ℝ E] in
theorem magnify (ι : Type*) [Fintype ι] {a : ℝ}
    (h : a ≤ period N + Motion.factor ι * period N + period N) :
    a ≤ (2 * Motion.factor ι + 6) * period N := by
  linarith only [h,mul_nonneg (Motion.factor_pos ι).le (period_pos N).le,period_pos N]

theorem rebase (d : Sharp q b N) (h : b ≤ m) (hx : x ∈ q.I) (hy : y ∈ q.I)
    {u v : Word A m} (same : endcap b v = endcap b u) :
    dist ((word f u).motion x) ((word f v).motion x) ≤
      period N + dist ((word f u).motion y) ((word f v).motion y) + period N := by
  obtain ⟨t,P,Q,p,r⟩ := rear f h same
  have shift (A : Word _ (m-b)) (z : E) (hz : z ∈ q.I) :
      (word f A * word f t).motion z = (word f A).motion ((word f t).value z) *
        (word f t).motion z :=
    Lift.product_motion _ _ (regular q t hz) (regular q A (at_word q t hz))
  rw [p,r,shift P x hx,shift Q x hx,Motion.right,shift P y hy,shift Q y hy,Motion.right]
  exact (dist_triangle4 _ _ _ _).trans (add_le_add
    (add_le_add (d.shift P (at_word q t hx) (at_word q t hy) (diameter q _ hx hy)) le_rfl)
    (d.shift Q (at_word q t hy) (at_word q t hx) (diameter q _ hy hx)))

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]

def field (f : A → Lift E) (x : E) (u : Word A m) := (word f u).motion x

def grade (e : OrthonormalBasis ι ℝ E) (f : A → Lift E) (x : E)
    (b N : ℕ) (μ : Measure (Word A m)) :=
  cost μ (record e N (field f x)) (caps A b m)

omit [LinearOrder ι] in
theorem grade_move (e : OrthonormalBasis ι ℝ E) (μ : Measure (Word A m)) [IsProbabilityMeasure μ]
    (d : Sharp q b N) (h : b ≤ m) (hx : x ∈ q.I) (hy : y ∈ q.I) :
    grade e f x b N μ ≤ grade e f y b N μ + penalty ι := by
  refine (comparison _ _ _ _).trans (add_le_add le_rfl (resolve e μ ?_))
  intro u v same
  exact magnify _ ((rebase d h hx hy (caps_equiv.mp same.1).2).trans
    (add_le_add (add_le_add le_rfl (record_close e same.2)) le_rfl))

end Pulse

end CutOverlaps.Lorentz
end
