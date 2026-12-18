import ConditionalPowers.ProductClockStop
import ConditionalPowers.EntropyLower
import ConditionalPowers.LabelNetGeometry
import Mathlib.Tactic

/-! The actual three bounded-ambiguity windows in the coarse/fine
entropy comparison. They depend on the observed label or known
prefix, not on the unobserved tail. -/
noncomputable section
namespace ConditionalPowers.BlockGridGeometry
open MeasureTheory Set Finset Real NormedSpace
open LabelNetGeometry EntropyLower EntropyObservations MeasureLabelEntropy
open ProductClockStop OrdinaryStop IndependentSuffix

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [Fintype J] [DecidableEq J] in
def clipVector (L : ℕ) (v : J→ℤ) : J→Grid L :=
  fun j=>clippedGrid L (v j:ℝ)

omit [Fintype J] [DecidableEq J] in
def observe (L : ℕ) (z : J→ℝ) : J→Grid L :=
  fun j=>clippedGrid L (z j)

omit [Fintype J] [DecidableEq J] in
def corner {L : ℕ} (a : J→Grid L) : J→ℝ := fun j=>(a j).val

omit [Fintype J] [DecidableEq J] in
theorem observe_measurable (L : ℕ) : Measurable (observe (J:=J) L) := by
  apply measurable_pi_lambda
  intro j
  apply Measurable.subtype_mk
  exact measurable_const.max (measurable_const.min (Int.measurable_floor.comp (measurable_pi_apply j)))

omit [Fintype J] [DecidableEq J] in
theorem observe_raw (L : ℕ) (z : J→ℝ) : observe L z=clipVector L (gridLabel z) := by
  funext j
  apply Subtype.ext
  simp only [observe,clipVector,gridLabel,clippedGrid,Int.floor_intCast]

def window (L : ℕ) (z : J→ℝ) (R : ℕ) : Finset (J→Grid L) :=
  by classical exact (labelWindow z R).image (clipVector L)

theorem window_card (L : ℕ) (z : J→ℝ) (R : ℕ) :
    (window L z R).card≤(2*R+1)^Fintype.card J := by
  classical
  exact Finset.card_image_le.trans_eq (label_window_card z R)

theorem observe_mem_window (L : ℕ) (x z : J→ℝ) (R : ℕ) (h : ‖x-z‖≤R) :
    observe L x∈window L z R := by
  classical
  rw [window,observe_raw]
  exact Finset.mem_image.mpr ⟨gridLabel x,window_contains x z R h,rfl⟩

omit [DecidableEq J] in
theorem corner_close (L : ℕ) (z : J→ℝ) (h : ∀ j,|z j|≤(L:ℝ)) :
    ‖z-corner (observe L z)‖≤1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr
  intro j
  change ‖z j-((clippedGrid L (z j)).val:ℝ)‖≤1
  rw [Real.norm_eq_abs,clippedGrid_eq (h j)]
  exact abs_le.mpr ⟨by linarith [Int.floor_le (z j)],by linarith [Int.lt_floor_add_one (z j)]⟩

theorem coarse_from_fine (L M : ℕ) (z : J→ℝ) {a : ℝ} (ha : 0≤a) (ha1 : a≤1)
    (h : ∀ j,|z j|≤(M:ℝ)) :
    observe L (a • z)∈window L (a • corner (observe M z)) 1 := by
  apply observe_mem_window
  rw [← smul_sub,norm_smul_of_nonneg ha]
  exact (mul_le_mul_of_nonneg_left (corner_close M z h) ha).trans (by simpa using ha1)

theorem tail_from_fine (L M : ℕ) (g b : J→ℝ) (h : ∀ j,|(g+b) j|≤(M:ℝ)) :
    observe L g∈window L (corner (observe M (g+b))-b) 1 := by
  apply observe_mem_window
  rw [show g-(corner (observe M (g+b))-b)=g+b-corner (observe M (g+b)) by abel]
  simpa only [Nat.cast_one] using corner_close M (g+b) h

variable {X Y W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]

/-- The three grid comparisons now have concrete windows: coarse
given prefix, coarse given fine, and the fresh tail given fine
and prefix. Their combined cost depends only on the observation
dimension and a uniform prefix-cylinder radius. -/
theorem grid_block_gain
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y)
    (word : X→W) (hw : Measurable word)
    (tail : W→X→Y) (hTailM : ∀ w,Measurable (tail w))
    (hTail : ∀ w,μ (word⁻¹' {w})≠0 →
      Measure.map (tail w) (ProbabilityTheory.cond μ (word⁻¹' {w}))=ν)
    (z : X→J→ℝ) (hz : Measurable z) (G : W→Y→J→ℝ) (hG : ∀ w,Measurable (G w))
    (shift center : W→J→ℝ) (L M P R : ℕ) {a : ℝ} (ha : 0≤a) (ha1 : a≤1)
    (hM : ∀ x j,|z x j|≤(M:ℝ))
    (hSplit : ∀ x,z x=G (word x) (tail (word x) x)+shift (word x))
    (hC : ∀ x,‖a • z x-center (word x)‖≤(R:ℝ)) :
    let c (x : X) := observe L (a • z x)
    let f (x : X) := observe M (z x)
    let g (w : W) (x : Y) := observe P (G w x)
    entropy μ c+(∑ w,labelProbability μ word w*entropy ν (g w))-
      2*((Fintype.card J:ℝ)*log 3)-(Fintype.card J:ℝ)*log (2*R+1)≤entropy μ f := by
  classical
  dsimp only
  let c (x : X) := observe L (a • z x)
  let f (x : X) := observe M (z x)
  let g (w : W) (x : Y) := observe P (G w x)
  have hc : Measurable c := (observe_measurable L).comp (measurable_const.smul hz)
  have hf : Measurable f := (observe_measurable M).comp hz
  have hg (w : W) : Measurable (g w) := (observe_measurable P).comp (hG w)
  let b₁ : ℝ := 3^Fintype.card J
  let b₂ : ℝ := (2*R+1)^Fintype.card J
  have h₁ : 0<b₁ := by dsimp only [b₁]; positivity
  have h₂ : 0<b₂ := by dsimp only [b₂]; positivity
  let T (w : W) (v : J→Grid M) := window P (corner v-shift w) 1
  let Wc (w : W) := window L (center w) R
  let Fc (v : J→Grid M) := window L (a • corner v) 1
  have hT (w : W) (v : J→Grid M) : ((T w v).card:ℝ)≤b₁ := by
    dsimp only [T,b₁]
    exact_mod_cast window_card P (corner v-shift w) 1
  have hWc (w : W) : ((Wc w).card:ℝ)≤b₂ := by
    dsimp only [Wc,b₂]
    exact_mod_cast window_card L (center w) R
  have hFc (v : J→Grid M) : ((Fc v).card:ℝ)≤b₁ := by
    dsimp only [Fc,b₁]
    exact_mod_cast window_card L (a • corner v) 1
  have hLocal (w : W) (x : X) (h : word x=w) : g w (tail w x)∈T w (f x) := by
    subst w
    dsimp only [g,T,f]
    have hh := hM x
    rw [hSplit x] at hh ⊢
    exact tail_from_fine P M (G (word x) (tail (word x) x)) (shift (word x)) hh
  have H := actual_prefix_block_bound μ ν word c f hw hc hf tail g hTailM hg hTail T h₁ hT hLocal
    Wc Fc h₂ h₁ hWc hFc
    (ae_of_all _ fun x=>observe_mem_window L (a • z x) (center (word x)) R (hC x))
    (ae_of_all _ fun x=>coarse_from_fine L M (z x) ha ha1 (hM x))
  have hLog₁ : log b₁=(Fintype.card J:ℝ)*log 3 := Real.log_pow _ _
  have hLog₂ : log b₂=(Fintype.card J:ℝ)*log (2*R+1) := Real.log_pow _ _
  rw [hLog₁,hLog₂] at H
  change entropy μ c+(∑ w,labelProbability μ word w*entropy ν (g w))-
    2*((Fintype.card J:ℝ)*log 3)-(Fintype.card J:ℝ)*log (2*R+1)≤entropy μ f
  linarith only [H]

/-- A concrete measure-theoretic entropy block with true product
stops, independent infinite suffixes, and the three physical grid
windows. The affine decomposition and radius are the inputs from
the underlying coded similarity geometry. -/
theorem actual_product_grid_block {K A : Type*} [Fintype K] [DecidableEq K]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : K→Measure A) [∀ k,IsProbabilityMeasure (p k)]
    (d : K→A→ℝ) (t : K→ℝ) (N : ℕ)
    (hN : ∀ k x,t k≤elapsed (d k) x N) (pad : K→A)
    (z : (K×ℕ→A)→J→ℝ) (hz : Measurable z)
    (G : (K→Word A N)→(K×ℕ→A)→J→ℝ) (hG : ∀ w,Measurable (G w))
    (shift center : (K→Word A N)→J→ℝ) (L M P R : ℕ) {a : ℝ} (ha : 0≤a) (ha1 : a≤1)
    (hM : ∀ x j,|z x j|≤(M:ℝ))
    (hSplit : ∀ x,let w := readTuple d t N hN pad x
      z x=G w (atCoords (dropCoords (fun k=>(w k).1.val)) x)+shift w)
    (hC : ∀ x,‖a • z x-center (readTuple d t N hN pad x)‖≤(R:ℝ)) :
    let μ := Measure.infinitePi (fun q : K×ℕ=>p q.1)
    let c (x : K×ℕ→A) := observe L (a • z x)
    let f (x : K×ℕ→A) := observe M (z x)
    let g (w : K→Word A N) (x : K×ℕ→A) := observe P (G w x)
    entropy μ c+(∑ w,labelProbability μ (readTuple d t N hN pad) w*entropy μ (g w))-
      2*((Fintype.card J:ℝ)*log 3)-(Fintype.card J:ℝ)*log (2*R+1)≤entropy μ f := by
  dsimp only
  exact grid_block_gain _ _ (readTuple d t N hN pad) (tuple_measurable d t N hN pad)
    (fun w=>atCoords (dropCoords (fun k=>(w k).1.val))) (fun _=>atCoords_measurable _)
    (tuple_conditioned_tail p d t N hN pad) z hz G hG shift center L M P R ha ha1 hM hSplit hC

#print axioms coarse_from_fine
#print axioms tail_from_fine
#print axioms grid_block_gain
#print axioms actual_product_grid_block

end ConditionalPowers.BlockGridGeometry
