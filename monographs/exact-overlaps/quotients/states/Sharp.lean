import Retained

/-!
# A sharp endpoint for sparse witnesses

Each digit a in {0,1}² gives the map x ↦ (x + a)/5. The independent law, the
common state, and the base family all stay fixed as the slope varies. We
work with the same endpoint reports and word tests as in `Retained`.
-/

noncomputable section

open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts Module
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Sharp

open CutOverlaps.Dictionary.MetricCode.Orient.Dyadic (Bit Digit E AxisLine coin mass corner)
open Scheme

/-! ## The source and its affine carrier -/

def law : Law Digit where
  μ := Line.independent coin
  erg := (Line.bernoulli coin).ergodic one_ne_zero
  ac := by rw [Line.independent_splice]

def input : SimInput Digit E where
  b a := (1/5 : ℝ) • corner a
  U _ := LinearIsometryEquiv.refl ℝ E
  r _ := 1/5
  pos _ := by norm_num
  small _ := by norm_num

abbrev system := input.system
abbrev base := system.bottom law
abbrev Choice := Candidate law system

theorem act (a : Digit) (z : E) :
    system.f a z = (1/5 : ℝ) • corner a + (1/5 : ℝ) • z := rfl

theorem word_mass {n : ℕ} (w : Word Digit n) :
    law.μ.real (MobiusOverlaps.Cuts.cylinder 0 w) = (1/4:ℝ)^n := by
  change (Line.independent coin).real _ = _
  rw [Line.Iid.probability, Line.Iid.weight]
  simp only [mass, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A label recoverable from both independent halves is almost surely constant. -/
theorem one_state {s : ℕ} (hs : s ∈ law.active) :
    ∀ᵐ x ∂law.μ, law.state x = s := by
  have e : joint law.μ 0 = law.μ := Line.independent_splice coin 0
  have h : ∀ᵐ x ∂joint law.μ 0, law.state x = law.right (future x) := e.symm ▸ law.agree
  have pairs : ∀ᵐ x ∂law.μ, ∀ᵐ y ∂law.μ, law.state x = law.right (future y) := by
    apply Measure.ae_ae_of_ae_prod (p := fun z => law.state z.1 = law.right (future z.2))
    filter_upwards [ae_of_ae_map (measurable_splice 0).aemeasurable h] with z hz
    have left : past (splice 0 z) = past z.1 := by
      funext i
      change splice 0 z (-(i:ℤ)-1) = z.1 (-(i:ℤ)-1)
      simp [splice, show -(i:ℤ)-1 < 0 by omega]
    have right : future (splice 0 z) = future z.2 := by
      funext i
      simp [future_at, splice]
    simpa only [Law.state, left, right] using hz
  obtain ⟨x, hx, good⟩ := law.witness hs pairs
  filter_upwards [good, law.agree] with y hy link
  exact link.trans (hy.symm.trans hx)

theorem active_singleton {s : ℕ} (hs : s ∈ law.active) : law.active = {s} := by
  ext t
  refine ⟨fun ht => ?_, fun e => (mem_singleton_iff.mp e).symm ▸ hs⟩
  obtain ⟨_, a, b⟩ := ((one_state ht).and (one_state hs)).exists
  exact a.symm.trans b

theorem loop {s : ℕ} (hs : s ∈ law.active) (a : Digit) : law.edge s a s := by
  have pos : 0 < law.μ.real {x | x 0 = a} := by
    exact Line.bernoulli_positive coin (fun b => by rw [mass]; norm_num) a
  have nz : law.μ {x | x 0 = a} ≠ 0 := by
    exact (ENNReal.toReal_pos_iff.mp pos).1.ne'
  have later : ∀ᵐ x ∂law.μ, law.state (shift 1 x) = s := by
    simpa only [Nat.cast_one] using (law.moves 1).quasiMeasurePreserving.ae (one_state hs)
  obtain ⟨x,hx,edge,first,last⟩ :=
    law.witness nz (law.edge_ae.and ((one_state hs).and later))
  rw [first, last, show x 0 = a from hx] at edge
  exact edge

/-- Each letter is a loop. Acting at a single point of the room and
subtracting the zero-letter image gives the two coordinate directions. -/
theorem room {s : ℕ} (hs : s ∈ law.active) : law.room system.Y s = ⊤ := by
  let L := law.room system.Y s
  obtain ⟨z, hz⟩ := (law.room_carries system.measurable s).live hs
  have moved (a : Digit) : system.f a z ∈ L := by
    have e : flats system.f [a] L = L := system.atlas law s a s (loop hs a)
    have m := (acts system.f [a] (L := L) (z := z)).mpr hz
    rw [e] at m
    exact m
  have zero : corner (fun _ => 0) = 0 := by
    ext i
    change (((0:Bit):ℕ):ℝ) = 0
    norm_num
  have directions (a : Digit) : corner a ∈ L.direction := by
    have m := AffineSubspace.vsub_mem_direction (moved a) (moved (fun _ => 0))
    rw [vsub_eq_sub, act, act, add_sub_add_right_eq_sub, zero, smul_zero, sub_zero] at m
    exact (Submodule.smul_mem_iff _ (by norm_num : (1/5 : ℝ) ≠ 0)).mp m
  have live : (L : Set E).Nonempty := ⟨z,hz⟩
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty live).mp
  apply top_unique
  intro v _
  have e : v = v 0 • corner ![1,0] + v 1 • corner ![0,1] := by
    ext i
    change v i = v 0 * ((![1,0] : Digit) i : ℝ) + v 1 * ((![0,1] : Digit) i : ℝ)
    fin_cases i <;> norm_num [Bit] <;> rfl
  rw [e]
  exact L.direction.add_mem (L.direction.smul_mem _ (directions _))
    (L.direction.smul_mem _ (directions _))

theorem invariant (V : AxisLine) (a : Digit) : direction (system.f a) V = V := by
  rw [show system.f a = input.f a from rfl, SimInput.rotation]
  exact Submodule.map_id V

def family (V : AxisLine) : Choice :=
  Similarities.intersection (S := system) law (invariant V)

theorem at_state (V : AxisLine) {s : ℕ} (hs : s ∈ law.active) :
    (family V).val s = V := by
  rw [family, Similarities.intersection_active _ hs, room hs,
    AffineSubspace.direction_top, inf_top_eq]

/-! ## Equal-length translations and irrational directions -/

/-- The numerator in each coordinate of the translation of a word. -/
def digits : (n : ℕ) → Word Digit n → Bit → ℕ
  | 0, _, _ => 0
  | n+1, w, j => 5 * digits n (fun i => w i.castSucc) j + (w (Fin.last n) j).val

theorem digits_unique {n : ℕ} {u v : Word Digit n}
    (e : ∀ j, digits n u j = digits n v j) : u = v := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have both (j : Bit) :
        digits n (fun i => u i.castSucc) j = digits n (fun i => v i.castSucc) j ∧
        (u (Fin.last n) j).val = (v (Fin.last n) j).val := by
      have h := e j
      rw [digits, digits] at h
      have hu : (u (Fin.last n) j).val < 2 := (u _ j).isLt
      have hv : (v (Fin.last n) j).val < 2 := (v _ j).isLt
      omega
    have earlier := ih (fun j => (both j).1)
    funext i
    refine Fin.lastCases ?_ ?_ i
    · exact funext fun j => Fin.ext (both j).2
    · intro k
      exact congrFun earlier k

theorem coordinates {n : ℕ} (w : Word Digit n) (z : E) (j : Bit) :
    (5:ℝ)^n * points system.f (List.ofFn w) z j = (digits n w j:ℝ) + z j := by
  induction n generalizing z with
  | zero =>
    rw [List.ofFn_zero, digits, pow_zero, Nat.cast_zero, zero_add, one_mul]
    rfl
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, points, move_append]
    change (5:ℝ)^(n+1) * points system.f (List.ofFn (fun i : Fin n => w i.castSucc))
      (system.f (w (Fin.last n)) z) j = _
    rw [pow_succ', mul_assoc, ih, digits]
    change 5 * ((digits n _ j:ℝ) + ((1/5 : ℝ) * (w (Fin.last n) j:ℝ) + 1/5*z j)) = _
    push_cast
    ring

def delta {n : ℕ} (u v : Word Digit n) : E :=
  points system.f (List.ofFn u) 0 - points system.f (List.ofFn v) 0

def rationalDifference {n : ℕ} (u v : Word Digit n) (j : Bit) : ℚ :=
  (digits n u j : ℚ) - (digits n v j : ℚ)

theorem scaled {n : ℕ} (u v : Word Digit n) (j : Bit) :
    (rationalDifference u v j : ℝ) = (5:ℝ)^n * delta u v j := by
  change _ = (5:ℝ)^n * (points system.f (List.ofFn u) 0 j -
      points system.f (List.ofFn v) 0 j)
  rw [mul_sub, coordinates, coordinates, add_sub_add_right_eq_sub]
  simp [rationalDifference]

theorem unique_translation {n : ℕ} {u v : Word Digit n} (h : delta u v = 0) : u = v := by
  apply digits_unique
  intro j
  have e := scaled u v j
  rw [h] at e
  change _ = (5:ℝ)^n * 0 at e
  rw [mul_zero, Rat.cast_eq_zero, rationalDifference, sub_eq_zero] at e
  exact_mod_cast e

def vector (t : ℝ) : E := WithLp.toLp 2 (![1,t] : Bit → ℝ)

def line (t : ℝ) : AxisLine := ℝ ∙ vector t

theorem on_line {t : ℝ} {v : E} (hv : v ∈ line t) : v 1 = t * v 0 := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
  change a * t = t * (a * 1)
  ring

theorem line_rank (t : ℝ) : finrank ℝ (line t) = 1 := by
  have nz : vector t ≠ 0 := by
    intro eq
    have h := congrArg (fun x : E => x 0) eq
    exact one_ne_zero (show (1:ℝ) = 0 from h)
  exact finrank_span_singleton nz

theorem line_injective : Function.Injective line := by
  intro t u eq
  have h : vector t ∈ line u := eq ▸ Submodule.mem_span_singleton_self _
  have e := on_line h
  change t = u * 1 at e
  rwa [mul_one] at e

theorem irrational_translation {t : ℝ} (ht : Irrational t) {n : ℕ}
    {u v : Word Digit n} (h : delta u v ∈ line t) : u = v := by
  have first : delta u v 0 = 0 := by
    by_contra ne
    apply ht.ne_rat (rationalDifference u v 1 / rationalDifference u v 0)
    rw [Rat.cast_div, scaled, scaled, on_line h, eq_div_iff (mul_ne_zero (by positivity) ne)]
    ring
  have second := on_line h
  rw [first, mul_zero] at second
  apply unique_translation
  ext j
  fin_cases j
  · exact first
  · exact second

/-! ## The actual word tests and endpoint reports -/

/-- No equal-length test with active endpoints can identify distinct words. -/
def Separates (V : Choice) : Prop :=
  ∀ ⦃n i j : ℕ⦄, i ∈ law.active → j ∈ law.active → ∀ u v : Word Digit n,
    hit V ((i,j),u,v) → u = v

theorem displacement {V : Choice} {n i j : ℕ} (hj : j ∈ law.active)
    {u v : Word Digit n} (h : hit V ((i,j),u,v)) : delta u v ∈ V.val i := by
  have hz : (0:E) ∈ law.room system.Y j := by
    rw [room hj]
    exact AffineSubspace.mem_top ..
  exact (system.scheme V).same_iff.mp h 0 hz

theorem separates_base : Separates base := by
  intro n i j _ hj u v h
  exact unique_translation (displacement hj h)

theorem separates_line {t : ℝ} (ht : Irrational t) : Separates (family (line t)) := by
  intro n i j hi hj u v h
  have d := displacement hj h
  rw [at_state _ hi] at d
  exact irrational_translation ht d

variable {V : Choice}

theorem diagonal {n : ℕ} {B : Set (Path Digit)} (sep : Separates V)
    {a : Test Digit n} (h : a ∈ available V B) : a.2.1 = a.2.2 := by
  obtain ⟨⟨i,j⟩,u,v⟩ := a
  obtain ⟨pos, _, test⟩ := h
  obtain ⟨x, ⟨_, hx⟩, first, last⟩ :=
    law.witness (ENNReal.toReal_pos_iff.mp pos).1.ne'
      (law.active_ae.and ((law.moves n).quasiMeasurePreserving.ae law.active_ae))
  have e : (law.state x, law.state (shift n x)) = (i,j) := congrArg Prod.fst hx
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact sep first last u v test

/-- Every available test is passed by the zero family. This uses no
bound on the list size and no measurability condition on the deletion. -/
theorem base_passes {n : ℕ} {B : Set (Path Digit)} (sep : Separates V)
    {a : Test Digit n} (h : a ∈ available V B) : hit base a := by
  unfold hit
  rw [diagonal sep h]
  rfl

theorem not_forced {s : ℕ} (hs : s ∈ law.active) {t : ℝ} (ht : Irrational t)
    (n : ℕ) (B : Set (Path Digit)) : ¬forced s base (family (line t)) n B := by
  rintro ⟨F,sub,_,least⟩
  have accepted : base ∈ pool base hit F := by
    exact ⟨le_rfl, fun _ ha => base_passes (separates_line ht) (sub ha)⟩
  have le : line t ≤ (⊥ : AxisLine) := by
    rw [← at_state (line t) hs]
    exact least.2 accepted s
  have e := line_rank t
  rw [bot_unique le, finrank_bot] at e
  exact Nat.zero_ne_one e

theorem literal_report (sep : Separates V) (n : ℕ) :
    ∀ᵐ x ∂law.μ, (system.scheme V).representative n x = block 0 n x := by
  filter_upwards [law.active_ae, (law.moves n).quasiMeasurePreserving.ae law.active_ae]
    with x first last
  apply Eq.symm
  apply sep first last
  unfold hit
  rw [letters]
  exact (system.scheme V).represents n x

theorem free_bits (sep : Separates V) (n : ℕ) :
    (system.scheme V).free law.μ n = 2 * n := by
  let R := (system.scheme V).representative n
  have m (u : Word Digit n) : Report.mass law.μ R u = (1/4:ℝ)^n := by
    rw [← word_mass u]
    apply measureReal_congr
    filter_upwards [literal_report sep n] with x e
    change (R x = u) = (block 0 n x = u)
    exact congrArg (· = u) e
  have h : Report.info law.μ R = fun _ => (2:ℝ) * n := by
    funext x
    rw [Report.info, m, CutOverlaps.bits, Real.log_pow, one_div, Real.log_inv,
      show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    push_cast
    have nz := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
    field_simp
  change (∫ x, Report.info law.μ R x ∂law.μ) = _
  rw [h, integral_const, probReal_univ, one_smul]

theorem rate (sep : Separates V) : system.rate V = Real.log 4 := by
  have r : (system.scheme V).rate = 2 := by
    apply le_antisymm
    · have h := (system.scheme V).at_most (a := 1) Nat.one_pos
      simpa only [free_bits sep, Nat.cast_one, mul_one, div_one] using h
    by_contra! low
    obtain ⟨n,hn,h⟩ := (system.scheme V).cheap low
    rw [free_bits sep, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn.ne')] at h
    exact lt_irrefl _ h
  rw [Similarities.rate, r, show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  norm_num

/-! ## The exact endpoint -/

def D := Real.log 4 / Real.log 5

theorem exponent : Trip.chi law system.ρ = Real.log 5 := by
  change (∫ _ : Path Digit, -Real.log (1/5) ∂law.μ) = _
  rw [integral_const, probReal_univ, one_smul, one_div, Real.log_inv, neg_neg]

theorem below_one : D < 1 := by
  rw [D, div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 5)), one_mul]
  exact Real.log_lt_log (by norm_num) (by norm_num)

theorem base_value (s : ℕ) : value s base base = D := by
  rw [value, sub_self, zero_add, rate separates_base, exponent]
  rfl

theorem endpoint {s : ℕ} (hs : s ∈ law.active) {t : ℝ} (ht : Irrational t) :
    value s base (family (line t)) = D + 1 := by
  rw [value, at_state _ hs, rate (separates_line ht), exponent]
  change (finrank ℝ (line t) : ℝ) - finrank ℝ (⊥ : AxisLine) + D = _
  rw [line_rank, finrank_bot, Nat.cast_one, Nat.cast_zero, sub_zero, add_comm]

theorem least {s : ℕ} (hs : s ∈ law.active) : IsLeast (system.scores base s) D := by
  refine ⟨⟨base, le_rfl, base_value s⟩, ?_⟩
  rintro _ ⟨V, above, rfl⟩
  change D ≤ value s base V
  rcases above.eq_or_lt with eq | lt
  · rw [← eq, base_value]
  have bound := second_one hs base base V le_rfl above lt.ne
  rw [base_value] at bound
  exact below_one.le.trans ((le_max_iff.mp bound).resolve_left below_one.not_ge)

theorem family_injective {s : ℕ} (hs : s ∈ law.active) :
    Function.Injective (fun t => family (line t)) := by
  intro t u e
  apply line_injective
  rw [← at_state (line t) hs, ← at_state (line u) hs]
  exact congrArg (fun V : Choice => V.val s) e

/-- A single independent source on four symbols and a single system on
the Euclidean plane attain the sharp endpoint. Uncountably many
families there admit only diagonal tests at every length. -/
theorem sharp :
    system.relative base = D ∧ Ball.Hausdorff (system.measure law) D ∧
    ∃ s : ℕ, law.active = {s} ∧ IsLeast (system.scores base s) D ∧
      {V | base ≤ V ∧ value s base V < D + 1}.Countable ∧
      ¬ {V | base ≤ V ∧ value s base V = D + 1 ∧ Separates V ∧
        ∀ n B, ¬forced s base V n B}.Countable := by
  obtain ⟨x, hs⟩ := law.active_ae.exists
  let s := law.state x
  have min := least hs
  obtain ⟨_, same, small, _⟩ := real_family input law base hs
  have dim : system.relative base = D := same.unique min
  have hd : Ball.Hausdorff (system.measure law) (system.relative base) :=
    (input.compatible law).exact
  rw [dim] at hd
  refine ⟨dim, hd, s, active_singleton hs, min, ?_, ?_⟩
  · rw [← dim]
    exact small
  intro count
  have slopes := count.preimage (family_injective hs)
  apply Set.not_countable_univ (α := ℝ)
  apply ((Set.countable_range (fun q : ℚ => (q : ℝ))).union slopes).mono
  intro t _
  by_cases h : t ∈ Set.range (fun q : ℚ => (q : ℝ))
  · exact Or.inl h
  have ht : Irrational t := h
  exact Or.inr ⟨fun _ => bot_le, endpoint hs ht, separates_line ht, not_forced hs ht⟩

/-- The exact level set at the endpoint of the open band in
`Witness.real_family` is already uncountable. -/
theorem endpoint_uncountable {s : ℕ} (hs : s ∈ law.active) :
    ¬ {V | base ≤ V ∧ value s base V = system.relative base + 1}.Countable := by
  obtain ⟨dim, _, t, active, _, _, large⟩ := sharp
  rw [active, mem_singleton_iff] at hs
  rw [dim, hs]
  intro h
  apply large
  apply h.mono
  rintro V ⟨above, cost, _, _⟩
  exact And.intro above cost

end CutOverlaps.History.Junction.Witness.Sharp
end
