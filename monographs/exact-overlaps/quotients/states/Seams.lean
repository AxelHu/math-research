import Retained

/-!
# Sharing the state at consecutive block boundaries

An alternative upper bound for the countable common-state supplement.
The conditional transition of two clipped endpoints replaces separate
descriptions of both endpoints and the deletion flag. The bound applies
at every later length, for every output cutoff. The cofinal-limit
consequences are in Unbounded.lean.
-/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts Module
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Seams
open Scheme

/-! ## Words on a measurable event -/

/-- Predict the flag with its true distribution and split its positive
branch uniformly over the alphabet. Only the realized flag needs positive
mass, so this includes events of probability zero or one. -/
theorem masked_bound {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    {B : Set Ω} (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Report Ω I)
    (m : MeasurableSet B) :
    Report.H μ (erase X m) ≤ Report.H μ ((erase X m).post Option.isSome) +
      μ.real B * (Real.log (Fintype.card I) / Real.log 2) := by
  let flag := (erase X m).post Option.isSome
  let p := Report.mass μ flag
  let b := (Fintype.card I : ℝ)
  have bp : 0 < b := by unfold b; positivity
  let q : Option I → ℝ := fun i => i.elim (p false) (fun _ => p true * b⁻¹)
  have nn : ∀ i, 0 ≤ q i := by
    rintro (_ | i)
    · exact Report.nn μ flag false
    · exact mul_nonneg (Report.nn μ flag true) (inv_pos.mpr bp).le
  have total : HasSum q 1 := by
    have sum : 1 = ∑ i, p i := (Report.total μ flag).unique (hasSum_fintype p)
    rw [Fintype.sum_bool] at sum
    convert hasSum_fintype q using 1
    rw [Fintype.sum_option]
    change (1:ℝ) = p false + ∑ _ : I, p true * b⁻¹
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (1:ℝ) = p false + b * (p true * b⁻¹)
    rw [mul_left_comm, mul_inv_cancel₀ bp.ne', mul_one]
    exact sum.trans (add_comm _ _)
  let c := Real.log b / Real.log 2
  have it : Integrable (Report.info μ flag) μ := (Report.uniform μ flag).1
  have extra := (integrable_const (μ := μ) c).indicator m
  have cost : ∀ᵐ x ∂μ, 0 < q (erase X m x) ∧
      bits (q (erase X m x)) = Report.info μ flag x + B.indicator (fun _ => c) x := by
    filter_upwards [Report.live μ flag] with x hx
    change 0 < p (erase X m x).isSome at hx
    change _ ∧ _ = bits (p (erase X m x).isSome) + _
    by_cases h : x ∈ B
    · have e : erase X m x = some (X x) := if_pos h
      rw [e] at hx
      change 0 < p true at hx
      rw [e, indicator_of_mem h]
      change 0 < p true * b⁻¹ ∧ bits (p true * b⁻¹) = bits (p true) + c
      refine ⟨mul_pos hx (inv_pos.mpr bp), ?_⟩
      rw [Report.bits_mul hx (inv_pos.mpr bp)]
      simp [bits, c]
    have e : erase X m x = none := if_neg h
    rw [e] at hx
    rw [e, indicator_of_notMem h, add_zero]
    exact ⟨hx, rfl⟩
  have bound := (Report.predict (X := erase X m) nn total (it.add extra) cost).2
  rw [integral_add' it extra, integral_indicator m, setIntegral_const, smul_eq_mul] at bound
  exact bound

/-! ## Conditioning on endpoint data -/

section Conditioning

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
variable {I : Type*} [Fintype I] [Nonempty I]

private theorem same_endpoint_info {Ω J K : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {R : Report Ω J} {S : Report Ω K} {x : Ω}
    (h : ∀ y, R y = R x ↔ S y = S x) : Report.info μ R x = Report.info μ S x := by
  have e : R.fibre (R x) = S.fibre (S x) := Set.ext h
  unfold Report.info Report.mass
  rw [e]

private theorem known_endpoint_info {Ω J K : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {R : Report Ω J} {S : Report Ω K} {x : Ω}
    (h : ∀ y, R y = R x → S y = S x) :
    Report.info μ (R.pair S) x = Report.info μ R x := by
  apply same_endpoint_info
  intro y
  exact ⟨fun e => congrArg Prod.fst e,fun e => Prod.ext e (h y e)⟩

omit [Nonempty A] in
/-- A finite report of the endpoint pair has exactly the same residual
entropy given the table as given the endpoint tag. -/
theorem endpoint_residual (d : Scheme p E) (n j : ℕ) (Z : Report (Path A) I)
    (endpoints : ∀ a b, ends p n a = ends p n b → Z a = Z b) :
    Report.H p.μ ((table d n j).pair Z) - Report.H p.μ (table d n j) =
      Report.H p.μ ((tag p n j).pair Z) - Report.H p.μ (tag p n j) := by
  unfold Report.H
  rw [← integral_sub (Report.uniform _ _).1 (Report.uniform _ _).1,
      ← integral_sub (Report.uniform _ _).1 (Report.uniform _ _).1]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  by_cases hx : x ∈ bad p n j
  · have same : ∀ y, table d n j y = table d n j x ↔ tag p n j y = tag p n j x := by
      intro y
      rw [missing d hx,tag_bad hx]
      by_cases hy : y ∈ bad p n j
      · rw [missing d hy,tag_bad hy]
        simp
      rw [read_good d hy,tag_good hy]
      simp
    refine congrArg₂ (· - ·) (same_endpoint_info ?_) (same_endpoint_info same)
    intro y
    change (table d n j y,Z y) = (table d n j x,Z x) ↔
      (tag p n j y,Z y) = (tag p n j x,Z x)
    rw [Prod.mk.injEq,Prod.mk.injEq,same y]
  have viaTag : ∀ y, tag p n j y = tag p n j x → Z y = Z x := by
    intro y h
    by_cases hy : y ∈ bad p n j
    · rw [tag_bad hy,tag_good hx] at h
      contradiction
    rw [tag_good hy,tag_good hx,Option.some.injEq,Subtype.mk.injEq] at h
    exact endpoints y x h
  have viaTable : ∀ y, table d n j y = table d n j x → Z y = Z x := by
    intro y h
    by_cases hy : y ∈ bad p n j
    · rw [missing d hy,read_good d hx] at h
      contradiction
    exact endpoints y x ((table_eq d hy hx).mp h).1
  rw [known_endpoint_info viaTable,known_endpoint_info viaTag,sub_self,sub_self]

/-- The spelling may be chosen for the whole block or assembled from
several packets. The endpoint report need not be retransmitted. -/
theorem spelling_endpoints (d : Scheme p E) {n : ℕ} {X : Report (Path A) (Word A n)}
    (x : d.spelling n X) (j : ℕ) (Z : Report (Path A) I)
    (endpoints : ∀ a b, ends p n a = ends p n b → Z a = Z b) :
    cost d n j ≤ Report.H p.μ (Z.pair X) - Report.H p.μ Z := by
  letI := upgradeStandardBorel A
  have joint := Report.submodular (Report.uniform p.μ (Z.pair X)).1
    (Report.uniform p.μ (tag p n j)).1 (Report.uniform p.μ Z).1
  have repeatZ : Report.H p.μ ((Z.pair X).pair Z) ≤ Report.H p.μ (Z.pair X) := by
    refine (Report.finer (Report.uniform _ _).1 ?_).2
    exact ae_of_all _ fun _ => ae_of_all _ fun _ e => Prod.ext e (congrArg Prod.fst e)
  have decoded : Report.H p.μ ((table d n j).pair Z) ≤
      Report.H p.μ ((Z.pair X).pair (tag p n j)) := by
    refine (Report.finer (Report.uniform _ _).1 ?_).2
    filter_upwards [x] with a ha
    filter_upwards [x] with b hb
    intro e
    have pair : Z.pair X b = Z.pair X a := congrArg Prod.fst e
    have endsEq : tag p n j b = tag p n j a := congrArg Prod.snd e
    have wordEq : X b = X a := congrArg Prod.snd pair
    refine Prod.ext ?_ (congrArg Prod.fst pair)
    change table d n j b = table d n j a
    by_cases c : b ∈ bad p n j <;> by_cases f : a ∈ bad p n j
    · rw [missing d c,missing d f]
    · rw [tag_bad c,tag_good f] at endsEq
      contradiction
    · rw [tag_good c,tag_bad f] at endsEq
      contradiction
    rw [tag_good c,tag_good f,Option.some.injEq,Subtype.mk.injEq] at endsEq
    refine (table_eq d c f).mpr ⟨endsEq,(d.representative_eq n endsEq).mpr ?_⟩
    rw [ends_val,ends_val,Prod.mk.injEq] at endsEq
    rw [←endsEq.1,←endsEq.2] at ha
    rw [wordEq] at hb
    exact d.same_trans hb (d.same_symm ha)
  unfold cost
  linarith only [joint,repeatZ,decoded,endpoint_residual d n j Z endpoints]

omit [Nonempty A] in
/-- Enlarging the box can only increase the cost, including when the
smaller box is empty. -/
theorem cost_mono (d : Scheme p E) (n : ℕ) {k j : ℕ} (le : k ≤ j) :
    cost d n k ≤ cost d n j := by
  have sub : box k ⊆ box j := by
    intro u hu
    obtain ⟨a,b⟩ := Finset.mem_product.mp hu
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ((Finset.mem_range.mp a).trans_le le),
       Finset.mem_range.mpr ((Finset.mem_range.mp b).trans_le le)⟩
  have erased {x} (hx : x ∈ bad p n j) : x ∈ bad p n k :=
    fun h => hx (sub h)
  have reads : ∀ a b, ends p n a = ends p n b → tag p n j a = tag p n j b := by
    intro a b e
    exact congrArg (fun z => (if h : z ∈ box j then some ⟨z,h⟩ else none : Label j)) e
  have residual := endpoint_residual d n k (tag p n j) reads
  have finer : Report.H p.μ (tag p n j) ≤ Report.H p.μ ((tag p n k).pair (tag p n j)) := by
    refine (Report.finer (Report.uniform _ _).1 ?_).2
    exact ae_of_all _ fun _ => ae_of_all _ fun _ e => congrArg Prod.snd e
  have decoded : Report.H p.μ ((table d n k).pair (tag p n j)) ≤
      Report.H p.μ (table d n j) := by
    refine (Report.finer (Report.uniform _ _).1 ?_).2
    refine ae_of_all _ fun x => ae_of_all _ fun y h => ?_
    change (table d n k y,tag p n j y) = (table d n k x,tag p n j x)
    by_cases a : y ∈ bad p n j <;> by_cases b : x ∈ bad p n j
    · rw [missing d (erased a),missing d (erased b),tag_bad a,tag_bad b]
    · rw [missing d a,read_good d b] at h
      contradiction
    · rw [read_good d a,missing d b] at h
      contradiction
    obtain ⟨e,w⟩ := (table_eq d a b).mp h
    refine Prod.ext ?_ (reads y x e)
    change table d n k y = table d n k x
    have iff : y ∈ bad p n k ↔ x ∈ bad p n k := by
      change ends p n y ∉ box k ↔ ends p n x ∉ box k
      rw [e]
    by_cases c : y ∈ bad p n k
    · rw [missing d c,missing d (iff.mp c)]
    exact (table_eq d c (mt iff.mpr c)).mpr ⟨e,w⟩
  unfold cost
  linarith only [residual,finer,decoded]

end Conditioning

/-! ## A shared mark and conditional subadditivity -/

section
variable {Ω I J K L : Type*} [MeasurableSpace Ω]
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype K] [Nonempty K] [Fintype L] [Nonempty L]

omit [Fintype J] [Nonempty J] in
private theorem cheaper (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Report Ω I) (Y : Report Ω J) [Countable J]
    (f : ∀ a b, X a = X b → Y a = Y b) : Report.H μ Y ≤ Report.H μ X := by
  exact (Report.finer (Report.uniform μ X).1 (ae_of_all _ fun x =>
    ae_of_all _ fun y => f y x)).2

omit [Nonempty L] in
private theorem shared (μ : Measure Ω) [IsProbabilityMeasure μ]
    [Nonempty Ω] [StandardBorelSpace Ω]
    (X : Report Ω I) (Y : Report Ω J) (Z : Report Ω K) (W : Report Ω L)
    (xz : ∀ a b, X a = X b → Z a = Z b)
    (yz : ∀ a b, Y a = Y b → Z a = Z b)
    (xy : ∀ a b, X a = X b → Y a = Y b → W a = W b) :
    Report.H μ W + Report.H μ Z ≤ Report.H μ X + Report.H μ Y := by
  have sub := Report.submodular (Report.uniform μ X).1
    (Report.uniform μ Y).1 (Report.uniform μ Z).1
  have left := cheaper μ X (X.pair Z) fun a b e => Prod.ext e (xz a b e)
  have right := cheaper μ Y (Y.pair Z) fun a b e => Prod.ext e (yz a b e)
  have whole := cheaper μ (X.pair Y) W fun a b e =>
    xy a b (congrArg Prod.fst e) (congrArg Prod.snd e)
  exact (add_le_add whole le_rfl).trans (sub.trans (add_le_add left right))

end

def clip (k s : ℕ) : Option (Fin k) := if h : s < k then some ⟨s,h⟩ else none

variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

def mark (p : Law A) (k : ℕ) :=
  (Report.point p.state_m).post (clip k)

def marks (p : Law A) (n k : ℕ) :=
  (mark p k).pair ((mark p k).pull (measurable_shift n))

def record (p : Law A) (k : ℕ) {n : ℕ} (X : Report (Path A) (Word A n)) :=
  (marks p n k).pair X

def priceAfter (p : Law A) (k : ℕ) {n : ℕ} (X : Report (Path A) (Word A n)) :=
  Report.H p.μ (record p k X) - Report.H p.μ (mark p k)

/-- Entropy of the clipped final state given the clipped initial state. -/
def transition (p : Law A) (n k : ℕ) :=
  Report.H p.μ (marks p n k) - Report.H p.μ (mark p k)

theorem append_bound (p : Law A) (k : ℕ) {n m : ℕ}
    (X : Report (Path A) (Word A n)) (Y : Report (Path A) (Word A m)) :
    priceAfter p k (joinWords X Y) ≤ priceAfter p k X + priceAfter p k Y := by
  letI := upgradeStandardBorel A
  have joint := shared p.μ (record p k X) ((record p k Y).pull (p.moves n).measurable)
    ((mark p k).pull (p.moves n).measurable) (record p k (joinWords X Y))
    (fun _ _ h => congrArg (fun z => z.1.2) h)
    (fun _ _ h => congrArg (fun z => z.1.1) h) (by
      intro a b ex ey
      refine Prod.ext (Prod.ext (congrArg (fun z => z.1.1) ex) ?_) ?_
      · change mark p k (shift ↑(n+m) a) = mark p k (shift ↑(n+m) b)
        rw [Nat.cast_add,←add_at,←add_at]
        exact congrArg (fun z => z.1.2) ey
      · have hx : X a = X b := congrArg Prod.snd ex
        have hy : Y (shift n a) = Y (shift n b) := congrArg Prod.snd ey
        change Fin.append (X a) (Y (shift n a)) = Fin.append (X b) (Y (shift n b))
        rw [hx,hy])
  rw [Report.h_pull (p.moves n),Report.h_pull (p.moves n)] at joint
  unfold priceAfter
  linarith only [joint]

private theorem clipped_value {s t k : ℕ} (a : s < k) (e : clip k s = clip k t) :
    s = t := by
  unfold clip at e
  rw [dif_pos a] at e
  split at e
  · exact congrArg Fin.val (Option.some.inj e)
  contradiction

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
private theorem marks_tag {n k : ℕ} (a b : Path A)
    (h : marks p n k a = marks p n k b) :
    tag p n k a = tag p n k b := by
  have good (x y : Path A) (hx : x ∉ bad p n k) (e : marks p n k x = marks p n k y) :
      tag p n k x = tag p n k y := by
    have mem : ends p n x ∈ box k := not_not.mp hx
    change (p.state x,p.state (shift n x)) ∈ Finset.range k ×ˢ Finset.range k at mem
    simp only [Finset.mem_product,Finset.mem_range] at mem
    have left : clip k (p.state x) = clip k (p.state y) := congrArg Prod.fst e
    have right : clip k (p.state (shift n x)) = clip k (p.state (shift n y)) :=
      congrArg Prod.snd e
    have eq : ends p n x = ends p n y := Prod.ext (clipped_value mem.1 left)
      (clipped_value mem.2 right)
    exact congrArg (fun z => if t : z ∈ box k then some ⟨z,t⟩ else none : ℕ × ℕ → Label k) eq
  by_cases ha : a ∈ bad p n k
  · by_cases hb : b ∈ bad p n k
    · rw [tag_bad ha,tag_bad hb]
    exact (good b a hb h.symm).symm
  exact good a b ha h

omit [Nonempty A] in
private theorem table_tag (d : Scheme p E) {n k : ℕ} (a b : Path A)
    (h : table d n k a = table d n k b) : tag p n k a = tag p n k b := by
  have fst (x : Path A) : (table d n k x).map Prod.fst = tag p n k x := by
    change ((tag p n k x).map (fun s => (s,d.representative n x))).map Prod.fst = _
    cases tag p n k x <;> rfl
  rw [←fst a,←fst b,h]

/-- The flag for the missing words costs nothing in addition to the two
clipped marks. The transition is charged conditionally on the first mark. -/
theorem record_bound (d : Scheme p E) (n k : ℕ) :
    priceAfter p k (d.representative n) ≤ cost d n k + transition p n k +
      p.μ.real (bad p n k) * (n * symbol A) := by
  letI := upgradeStandardBorel A
  let M := marks p n k
  let T := table d n k
  have m : MeasurableSet (bad p n k) := (ends p n).outside_m (box k)
  let X := d.representative n
  let Y := erase X m
  have h₁ := shared p.μ M T (tag p n k) (M.pair T)
    marks_tag (table_tag d) (fun _ _ e f => Prod.ext e f)
  have h₂ := shared p.μ (M.pair T) Y (Y.post Option.isSome) (record p k X) (by
      intro a b e
      have z : tag p n k a = tag p n k b := marks_tag a b (congrArg Prod.fst e)
      change (if a ∈ bad p n k then some (X a) else none).isSome =
        (if b ∈ bad p n k then some (X b) else none).isSome
      by_cases ha : a ∈ bad p n k <;> by_cases hb : b ∈ bad p n k
      · simp [ha,hb]
      · rw [tag_bad ha,tag_good hb] at z
        contradiction
      · rw [tag_good ha,tag_bad hb] at z
        contradiction
      simp [ha,hb])
    (fun _ _ e => congrArg Option.isSome e) (by
      intro a b e f
      have mm : M a = M b := congrArg Prod.fst e
      refine Prod.ext mm ?_
      change (if a ∈ bad p n k then some (X a) else none) =
        (if b ∈ bad p n k then some (X b) else none) at f
      by_cases ha : a ∈ bad p n k <;> by_cases hb : b ∈ bad p n k
      · simpa [ha,hb] using f
      · simp [ha,hb] at f
      · simp [ha,hb] at f
      exact ((table_eq d ha hb).mp (congrArg Prod.snd e)).2)
  have h₃ := masked_bound p.μ X m
  simp only [Word,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow,
    mul_div_assoc] at h₃
  change Report.H p.μ Y ≤ Report.H p.μ (Y.post Option.isSome) +
    p.μ.real (bad p n k) * (n * symbol A) at h₃
  unfold priceAfter cost transition
  dsimp only [T,M,Y,X] at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]


/-! ## Many packets and a literal suffix -/

omit [MeasurableSingletonClass A] in
theorem price_nonneg (p : Law A) (k : ℕ) {n : ℕ} (X : Report (Path A) (Word A n)) :
    0 ≤ priceAfter p k X :=
  sub_nonneg.mpr (cheaper p.μ (record p k X) (mark p k)
    fun _ _ e => congrArg (fun z => z.1.1) e)

theorem packets (d : Scheme p E) (k n t : ℕ) :
    ∃ X : Report (Path A) (Word A (t*n)), d.spelling (t*n) X ∧
      priceAfter p k X ≤ t * priceAfter p k (d.representative n) := by
  induction t with
  | zero =>
      rw [zero_mul,Nat.cast_zero,zero_mul]
      refine ⟨d.representative 0,d.canonical 0,sub_nonpos.mpr ?_⟩
      refine cheaper p.μ (mark p k) (record p k (d.representative 0)) ?_
      intro a b h
      refine Prod.ext (Prod.ext h ?_) (Subsingleton.elim _ _)
      change mark p k (shift ↑(0 : ℕ) a) = mark p k (shift ↑(0 : ℕ) b)
      simpa only [Nat.cast_zero,shift_zero,id_eq]
  | succ t ih =>
      obtain ⟨X,x,b⟩ := ih
      rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
      exact ⟨_,d.join x (d.canonical n),(append_bound p k X (d.representative n)).trans
        (add_le_add b le_rfl)⟩

theorem with_tail (d : Scheme p E) {k n : ℕ} {X : Report (Path A) (Word A n)}
    (x : d.spelling n X) (r j : ℕ) :
    cost d (n+r) j ≤ priceAfter p k X + r * symbol A := by
  obtain ⟨Y,y,b⟩ := d.raw_price p.μ n r
  let Z := Y.pull (measurable_shift n)
  have lower := spelling_endpoints d (d.join x y) j (mark p k)
    (fun _ _ e => congrArg (clip k) (congrArg Prod.fst e))
  obtain ⟨_,total⟩ := Report.combined (Report.uniform p.μ (record p k X)).1
    (Report.uniform p.μ Z).1
  have decode := cheaper p.μ ((record p k X).pair Z)
    ((mark p k).pair (joinWords X Y)) (by
      intro a b h
      have hx : X a = X b := congrArg (fun z => z.1.2) h
      have hy : Y (shift n a) = Y (shift n b) := congrArg Prod.snd h
      refine Prod.ext (congrArg (fun z => z.1.1.1) h) ?_
      change Fin.append (X a) (Y (shift n a)) = Fin.append (X b) (Y (shift n b))
      rw [hx,hy])
  change Report.H p.μ Z ≤ r * symbol A at b
  unfold priceAfter
  linarith only [lower,total,decode,b]

/-- No one-time charge for the first mark, even when the output cutoff
is different. The only loss at the last incomplete block is its length. -/
theorem packet_cost (d : Scheme p E) (m j n k : ℕ) :
    cost d m j ≤ (m/n : ℕ) * priceAfter p k (d.representative n) +
      (m%n : ℕ) * symbol A := by
  obtain ⟨X,x,b⟩ := packets d k n (m/n)
  have h := (with_tail (k:=k) d x (m%n) j).trans (add_le_add b le_rfl)
  rwa [Nat.div_add_mod' m n] at h

theorem packet_average (d : Scheme p E) (m j : ℕ) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    cost d m j / m ≤ priceAfter p k (d.representative n) / n +
      (m%n : ℕ) * symbol A / m := by
  have nn := price_nonneg p k (d.representative n)
  have small : (m/n : ℕ) * priceAfter p k (d.representative n) ≤
      (m:ℝ) * (priceAfter p k (d.representative n) / n) := by
    rw [←mul_div_assoc,le_div_iff₀ (by positivity : 0 < (n:ℝ)),mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self m n) nn
  apply (div_le_div_of_nonneg_right ((packet_cost d m j n k).trans
    (add_le_add small le_rfl)) (Nat.cast_nonneg _)).trans
  rw [add_div]
  apply add_le_add_left
  by_cases hm : m = 0
  · simp [hm,div_nonneg nn (Nat.cast_nonneg n)]
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast hm : (m:ℝ) ≠ 0)]

theorem packet_rate (d : Scheme p E) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    d.rate ≤ priceAfter p k (d.representative n) / n := by
  have top : Tendsto (fun t : ℕ => t*n) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.le_mul_of_pos_right t hn) tendsto_id
  refine le_of_tendsto ((diagonal d).comp top) (Eventually.of_forall fun t => ?_)
  simpa only [Nat.mul_mod_left,Nat.cast_zero,zero_mul,zero_div,add_zero] using
    packet_average d (t*n) (t*n) hn k

/-! ## Finite upper bounds and certification -/

/-- Actual conditional transition entropy and true probability of an
omitted row. Both use only the joint distribution of the clipped states. -/
def fee (p : Law A) (n k : ℕ) :=
  transition p n k / n + p.μ.real (bad p n k) * symbol A

def envelope (p : Law A) (n k : ℕ) :=
  (Real.log (k+1 : ℝ) / Real.log 2) / n + 2*p.μ.real (tail p k) * symbol A

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem transition_le (p : Law A) (n k : ℕ) :
    transition p n k ≤ Report.H p.μ (mark p k) := by
  have h := (Report.combined (Report.uniform p.μ (mark p k)).1
    (Report.uniform p.μ ((mark p k).pull (p.moves n).measurable)).1).2
  rw [Report.h_pull (p.moves n)] at h
  exact sub_le_iff_le_add'.mpr h

omit [MeasurableSingletonClass A] in
theorem fee_bound (p : Law A) (n k : ℕ) :
    fee p n k ≤ envelope p n k := by
  have mark_bound := (Report.uniform p.μ (mark p k)).2
  simp only [Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at mark_bound
  exact add_le_add
    (div_le_div_of_nonneg_right ((transition_le p n k).trans mark_bound) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right (exposure p k n) (symbol_nn A))

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem improves (p : Law A) (n k : ℕ) : envelope p n k ≤ overhead p n k := by
  have card : Fintype.card (Label k) = k*k+1 := by
    have e := Fintype.card_option (α:=↥(box k))
    have f : Fintype.card (↥(box k)) = k*k := by
      rw [Fintype.card_coe]
      exact (Finset.card_product (Finset.range k) (Finset.range k)).trans (by simp)
    rw [f] at e
    exact e
  have t : k ≤ k*k := by nlinarith
  have log_le := Real.log_le_log (by positivity : 0 < (k:ℝ)+1)
    (by exact_mod_cast Nat.succ_le_succ t : (k:ℝ)+1 ≤ ↑(k*k+1 : ℕ))
  unfold envelope overhead tagPrice
  rw [card]
  exact add_le_add (div_le_div_of_nonneg_right
    ((div_le_div_of_nonneg_right log_le log_two_pos.le).trans (le_add_of_nonneg_right zero_le_one))
    (Nat.cast_nonneg _)) le_rfl

theorem allowance (d : Scheme p E) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    priceAfter p k (d.representative n) / n ≤ cost d n k / n + fee p n k := by
  have np : 0 < (n:ℝ) := by positivity
  unfold fee
  rw [div_le_iff₀ np,add_mul,add_mul,div_mul_cancel₀ _ np.ne',div_mul_cancel₀ _ np.ne']
  linarith only [record_bound d n k]

variable [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
    {T V : Candidate p S} {s : ℕ}

def margin (p : Law A) (S : Similarities A E) (n k : ℕ) :=
  fee p n k * factor p S

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem explicit_bound (p : Law A) (S : Similarities A E) (n k : ℕ) :
    margin p S n k ≤ envelope p n k * factor p S ∧
      envelope p n k * factor p S ≤ error p S n k := by
  have fp := (factor_pos p S).le
  exact ⟨mul_le_mul_of_nonneg_right (fee_bound p n k) fp,
    mul_le_mul_of_nonneg_right (improves p n k) fp⟩

theorem upper (s : ℕ) (T V : Candidate p S) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    value s T V ≤ finiteValue s T V n k + margin p S n k := by
  have le := mul_le_mul_of_nonneg_right
    ((packet_rate (S.scheme V) hn k).trans (allowance _ hn k)) (factor_pos p S).le
  rw [value_eq]
  unfold finiteValue margin
  linarith only [le]

theorem later (s : ℕ) (T V : Candidate p S) {n : ℕ} (hn : 0 < n) (k m j : ℕ) :
    finiteValue s T V m j ≤ finiteValue s T V n k + margin p S n k + remainder p S n m := by
  have le := mul_le_mul_of_nonneg_right
    ((packet_average (S.scheme V) m j hn k).trans
      (add_le_add (allowance (S.scheme V) hn k) le_rfl)) (factor_pos p S).le
  unfold finiteValue margin remainder
  linarith only [le]

theorem certificate {b : ℝ} (bound : SecondLower s T b) (tv : T ≤ V)
    {n k : ℕ} (hn : 0 < n) (h : finiteValue s T V n k + margin p S n k < b) :
    value s T V < b ∧ ∀ W, T ≤ W → W ≠ V → b ≤ value s T W ∧
      ∀ m j, 0 < m →
        finiteValue s T V n k + margin p S n k + remainder p S n m + margin p S m j < b →
        finiteValue s T V m j < finiteValue s T W m j := by
  have low := (upper s T V hn k).trans_lt h
  refine ⟨low,?_⟩
  intro W tw ne
  have high := (le_max_iff.mp (bound V W tv tw ne.symm)).resolve_left low.not_ge
  refine ⟨high,?_⟩
  intro m j hm small
  linarith only [later s T V hn k m j,small,high,upper s T W hm j]

end CutOverlaps.History.Junction.Witness.Seams
end
