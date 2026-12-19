import MultiplicativeConvolutions.RenewalCutSemigroup
import MultiplicativeConvolutions.IndependentStoppedTails

/-! Measurable actual renewal states for a finite family of signed
affine clocks, with arbitrary initial delays. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualRenewalState
open Set Finset MeasureTheory
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.RenewalCutSemigroup
open MultiplicativeConvolutions.BernoulliPrefixLaw

variable {m : ℕ}

theorem measurable_elapsed (d : Fin m→ℝ) (n : ℕ) : Measurable (fun x=>elapsed d x n) := by
  induction n with
  | zero => simp [elapsed]
  | succ n ih =>
    simp only [elapsed_succ]
    exact ih.add ((measurable_of_countable d).comp (measurable_pi_apply n))

theorem measurable_prefixSlope (s : Fin m→ℝ) (n : ℕ) :
    Measurable (fun x=>prefixSlope s x n) := by
  induction n with
  | zero => simp [prefixSlope]
  | succ n ih =>
    have H : (fun x=>prefixSlope s x (n+1))=(fun x=>prefixSlope s x n*s (x n)) :=
      funext fun _=>Finset.prod_range_succ _ _
    rw [H]
    exact ih.mul ((measurable_of_countable s).comp (measurable_pi_apply n))

variable {X : Type*} [MeasurableSpace X] {f : X→ℕ→Fin m} {u : X→ℝ}

theorem measurable_selected_cut (d : Fin m→ℝ) {a : ℝ} (ha : 0<a)
    (hA : ∀ j,a≤d j) (hf : Measurable f) (hu : Measurable u) :
    Measurable (fun x=>firstCut d ha hA (f x) (u x)) :=
  measurable_find (fun x=>exists_cut d ha hA (f x) (u x))
    (fun n=>measurableSet_le hu ((measurable_elapsed d n).comp hf))

theorem measurable_of_measurable_index {Y : Type*} [MeasurableSpace Y]
    {g : X→ℕ} (hg : Measurable g) (F : ℕ→X→Y) (hF : ∀ n,Measurable (F n)) :
    Measurable (fun x=>F (g x) x) :=
  (measurable_from_prod_countable_left hF : Measurable (fun p : X×ℕ=>F p.2 p.1)).comp
    (measurable_id.prodMk hg)

variable {I : Type*} {n : I→ℕ}

abbrev State (I : Type*) := I→ℝ×ℝ
abbrev Path (n : I→ℕ) := ∀ i,ℕ→Fin (n i)

variable (s : ∀ i,Fin (n i)→ℝ) {a : ℝ} (ha : 0<a)
  (hA : ∀ i j,a≤clockDuration (s i) j)

def stateCut (t : ℝ) (c : State I) (x : Path n) (i : I) : ℕ :=
  firstCut (clockDuration (s i)) ha (hA i) (x i) (t-(c i).1)

def advance (t : ℝ) (c : State I) (x : Path n) (i : I) : ℝ×ℝ :=
  ((c i).1+elapsed (clockDuration (s i)) (x i) (stateCut s ha hA t c x i)-t,
    Real.exp t*(c i).2*prefixSlope (s i) (x i) (stateCut s ha hA t c x i))

def unused (t : ℝ) (c : State I) (x : Path n) (i : I) (j : ℕ) : Fin (n i) :=
  x i (stateCut s ha hA t c x i+j)

theorem measurable_stateCut (t : ℝ) (i : I) :
    Measurable (fun p : State I×Path n=>stateCut s ha hA t p.1 p.2 i) :=
  measurable_selected_cut _ ha (hA i) ((measurable_pi_apply i).comp measurable_snd)
    (measurable_const.sub (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)))

theorem measurable_advance (t : ℝ) :
    Measurable (fun p : State I×Path n=>advance s ha hA t p.1 p.2) := by
  apply measurable_pi_lambda
  intro i
  have hp := (measurable_pi_apply i).comp (measurable_fst : Measurable (Prod.fst : State I×Path n→State I))
  have hx := (measurable_pi_apply i).comp (measurable_snd : Measurable (Prod.snd : State I×Path n→Path n))
  have he := measurable_of_measurable_index (measurable_stateCut s ha hA t i)
    (fun N p=>elapsed (clockDuration (s i)) (p.2 i) N)
    (fun N=>(measurable_elapsed _ N).comp hx)
  have hr := measurable_of_measurable_index (measurable_stateCut s ha hA t i)
    (fun N p=>prefixSlope (s i) (p.2 i) N)
    (fun N=>(measurable_prefixSlope _ N).comp hx)
  exact (((measurable_fst.comp hp).add he).sub measurable_const).prodMk
    ((measurable_const.mul (measurable_snd.comp hp)).mul hr)

theorem measurable_unused (t : ℝ) :
    Measurable (fun p : State I×Path n=>unused s ha hA t p.1 p.2) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  exact measurable_of_measurable_index (measurable_stateCut s ha hA t i)
    (fun N p=>p.2 i (N+j))
    (fun N=>(measurable_pi_apply (N+j)).comp ((measurable_pi_apply i).comp measurable_snd))

theorem advance_semigroup_pointwise (t : ℝ) {b : ℝ} (hb : 0≤b) (c : State I) (x : Path n) :
    advance s ha hA (t+b) c x =
      advance s ha hA b (advance s ha hA t c x) (unused s ha hA t c x) := by
  funext i
  have H := actual_signed_state_semigroup (s i) ha (hA i) (x i) (c i).2 (c i).1 t hb
  let p := stateCut s ha hA t c x i
  let q := stateCut s ha hA b (advance s ha hA t c x) (unused s ha hA t c x) i
  let r := stateCut s ha hA (t+b) c x i
  change r=p+q ∧ Real.exp (t+b)*(c i).2*prefixSlope (s i) (x i) r =
    Real.exp b*(Real.exp t*(c i).2*prefixSlope (s i) (x i) p)*
      prefixSlope (s i) (fun j=>x i (p+j)) q at H
  apply Prod.ext
  · change (c i).1+elapsed (clockDuration (s i)) (x i) r-(t+b) =
      (c i).1+elapsed (clockDuration (s i)) (x i) p-t+
        elapsed (clockDuration (s i)) (fun j=>x i (p+j)) q-b
    rw [H.1,elapsed_add]
    ring
  · exact H.2

end MultiplicativeConvolutions.ActualRenewalState
