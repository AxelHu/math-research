import CutOverlaps.CompanionLoss
import CutOverlaps.CompanionRectangles
import CutOverlaps.CompanionStationarity

/-! The initial bits of each ray are precisely the finite strings used in the stationary mixture. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

local notation "CopyTape" => Path (Bool ⊕ Bool)
local notation "CopyRay" => Ray Bool Bool

def copying : Model Bool Bool where
  w := Copy.w
  m := Copy.m
  weight := Copy.w_pos
  positive := Copy.m_pos
  one := Copy.total
  size := Copy.size
  label := fun _ => 1/2
  full := fun _ => by norm_num
  total := by rw [tsum_fintype,Fintype.sum_bool,ENNReal.add_halves]

def viewed (z : CopyRay) : CopyTape := fun i => z i.toNat
def beforeBit (z : CopyRay) : List Bool := (frag (viewed z)).reverse

theorem viewed_measurable : Measurable viewed := measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem beforeBit_measurable [MeasurableSpace (List Bool)] [MeasurableSingletonClass (List Bool)] :
    Measurable beforeBit :=
  (measurable_of_countable List.reverse).comp (frag_measurable.comp viewed_measurable)

theorem frag_push (x : CopyTape) (u : List Bool) (z : CopyRay) (hz : starts z)
    (h : later x = push u z) : frag x = u := by
  have endAt : stop u.length x := by
    change waiting (later x) u.length
    rw [h]
    exact wait_push _ hz
  rw [frag_eq endAt]
  apply List.ext_getElem
  · simp [fragAt]
  intro i h₁ h₂
  have val : x i = Sum.inl u[i] := (congrFun h i).trans (push_bit _ h₂)
  simp [fragAt,val,bit]

theorem fragments (i : List Bool × List Bool) (z : Pair Bool Bool)
    (a : starts z.1) (b : starts z.2) :
    beforeBit (older (atCut i z)) = i.1 ∧ frag (atCut i z) = i.2 := by
  refine ⟨?_,frag_push _ _ _ b (later_cut i z)⟩
  have later_view (v : CopyRay) : later (viewed v) = v := by
    ext j
    simp [later,viewed]
  unfold beforeBit
  rw [frag_push _ i.1.reverse _ a ((later_view _).trans (older_cut i z)),List.reverse_reverse]
end CutOverlaps.Renewal
end

/-! The past and the actual point of the nonlinear coding carry infinite mutual information. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

local notation "CopyTape" => Path (Bool ⊕ Bool)
local notation "CopyRay" => Ray Bool Bool

open InformationTheory

variable (W : Wall copying)

theorem fragment_law (a b : List Bool) :
    W.law.real {x | beforeBit (older x) = a ∧ readFrag (Line.point maps x) = b} =
      Copy.w (a ++ b) / Copy.m := by
  letI : MeasurableSpace (List Bool) := ⊤
  letI : MeasurableSingletonClass (List Bool) := ⟨by simp⟩
  have measurable : MeasurableSet {x : CopyTape |
      beforeBit (older x) = a ∧ readFrag (Line.point maps x) = b} :=
    ((beforeBit_measurable.comp older_measurable) (measurableSet_singleton a)).inter
      ((readFrag_measurable.comp maps_measurable) (measurableSet_singleton b))
  rw [Measure.real_def,W.inspect measurable a b,copying.part_real]
  · rfl
  intro i z l r
  obtain ⟨left,right⟩ := fragments i z l r
  simp only [mem_setOf_eq,readFrag_eq,left,right,Prod.ext_iff]

theorem shared :
    klDiv (W.law.map (fun x => (older x,Line.point maps x)))
      ((W.law.map older).prod (W.law.map (Line.point maps))) = ∞ := by
  letI : MeasurableSpace (List Bool) := ⊤
  letI : MeasurableSingletonClass (List Bool) := ⟨by simp⟩
  exact infinite_information W.law older_measurable maps_measurable
    beforeBit_measurable readFrag_measurable (fragment_law W)
end CutOverlaps.Renewal
end

/-! A bit bounded by two markers is exactly a one-bit gap sampled at its first position. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

local notation "CopyTape" => Path (Bool ⊕ Bool)
local notation "CopyRay" => Ray Bool Bool

abbrev GapPair := List Bool × List Bool
def dot (b : Bool) : GapPair := ([],[b])

def toggle := Equiv.swap (dot false) (dot true)

theorem solitary_iff (x : CopyTape) : solitary x ↔ x ∈ gap 0 1 := by
  have before : waiting (older x) 0 ↔ ∃ b, x (-1) = Sum.inr b := by
    simp [waiting,older]
  have after : waiting (later x) 1 ↔
      (∃ b, x 0 = Sum.inl b) ∧ ∃ b, x 1 = Sum.inr b := by
    simp [waiting,later]
  simp only [gap,mem_setOf_eq,before,after,solitary]

theorem solitary_cut (i : GapPair) (z : Pair Bool Bool) (ha : starts z.1) (hb : starts z.2) :
    solitary (atCut i z) ↔ i = dot false ∨ i = dot true := by
  rw [solitary_iff,gap_cut _ _ ha hb]
  rcases i with ⟨_ | ⟨x,u⟩,v⟩
  · rcases v with _ | ⟨b,v⟩
    · simp [dot]
    cases b <;> simp [dot]
  simp [dot]

theorem flip_dot (b : Bool) (z : Pair Bool Bool) (ha : starts z.1) (hb : starts z.2) :
    flip (atCut (dot b) z) = atCut (dot (!b)) z := by
  have h := (solitary_cut (dot b) z ha hb).mpr (by cases b <;> simp)
  funext i
  by_cases zero : i = 0
  · subst i
    rw [flip_zero h]
    rfl
  rw [flip_off _ zero]
  by_cases neg : i < 0
  · simp [atCut,neg,dot]
  have pos : i.toNat = (i.toNat-1)+1 := by omega
  simp only [atCut,neg,if_false]
  rw [pos]
  rfl

theorem flip_cut (i : GapPair) (z : Pair Bool Bool) (ha : starts z.1) (hb : starts z.2) :
    flip (atCut i z) = atCut (toggle i) z := by
  by_cases l : i = dot false
  · subst i
    rw [toggle,Equiv.swap_apply_left]
    exact flip_dot false z ha hb
  by_cases r : i = dot true
  · subst i
    rw [toggle,Equiv.swap_apply_right]
    exact flip_dot true z ha hb
  rw [toggle,Equiv.swap_apply_of_ne_of_ne l r,flip_fixed]
  exact fun h => (solitary_cut i z ha hb).mp h |>.elim l r
end CutOverlaps.Renewal
end

/-! A measure-preserving involution toggles an isolated bit. Its active set has the exact stationary intensity. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

local notation "CopyTape" => Path (Bool ⊕ Bool)
local notation "CopyRay" => Ray Bool Bool

variable (W : Wall copying)

theorem mix_permute {X I : Type*} [MeasurableSpace X] [Countable I] {f : X → X}
    (hf : Measurable f) (e : I ≃ I) (a : I → ℝ≥0∞) (p : I → Measure X)
    (keep : ∀ i, a i = a (e i)) (act : ∀ i, (p i).map f = p (e i)) :
    (mix a p).map f = mix a p := by
  ext E he
  rw [mix_map _ _ hf,mix_apply,mix_apply]
  exact (tsum_congr fun i => congrArg₂ (· * ·) (keep i)
    (congrArg (fun μ : Measure X => μ E) (act i))).trans (e.tsum_eq fun i => a i * p i E)

theorem dot_weight (b : Bool) :
    copying.split (dot b) = ENNReal.ofReal (Copy.p 1 / (2*Copy.m)) := by
  change ENNReal.ofReal (1/Copy.m) * ENNReal.ofReal (Copy.w [b]) = _
  rw [← ENNReal.ofReal_mul (one_div_pos.mpr Copy.m_pos).le,Copy.singleton]
  congr 1
  ring

theorem flip_invariant : W.law.map flip = W.law := by
  refine mix_permute flip_measurable toggle copying.split W.slice ?_ ?_
  · intro i
    by_cases h : i = dot false
    · subst i
      rw [toggle,Equiv.swap_apply_left,dot_weight,dot_weight]
    by_cases k : i = dot true
    · subst i
      rw [toggle,Equiv.swap_apply_right,dot_weight,dot_weight]
    rw [toggle,Equiv.swap_apply_of_ne_of_ne h k]
  intro i
  rw [Wall.slice,Wall.slice,Measure.map_map flip_measurable (atCut_measurable _)]
  apply Measure.map_congr
  filter_upwards [W.outside] with z hz
  exact flip_cut i z hz.1 hz.2

theorem isolated : W.law.real {x | solitary x} = Copy.p 1 / Copy.m := by
  have cut (i : GapPair) : W.slice i {x | solitary x} =
      if i = dot false ∨ i = dot true then 1 else 0 :=
    W.event i solitary_measurable _ (solitary_cut i)
  rw [Measure.real_def,Wall.law,mix_apply,tsum_eq_sum (s := {dot false,dot true})]
  · have ne : dot false ≠ dot true := by simp [dot]
    rw [Finset.sum_pair ne,cut,cut,dot_weight,dot_weight,if_pos (Or.inl rfl),if_pos (Or.inr rfl),
      mul_one,ENNReal.toReal_add (by finiteness) (by finiteness)]
    have pos := Copy.m_pos
    have := Copy.p_pos 1
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  intro i hi
  rw [cut,if_neg (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hi),mul_zero]
end CutOverlaps.Renewal
end

/-! Expose the next two markers and the two words following them, keeping the rest of the path independent. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

local notation "CopyTape" => Path (Bool ⊕ Bool)
local notation "CopyRay" => Ray Bool Bool

variable (W : Wall copying)

abbrev BlockData := Bool × List Bool
abbrev MarkData := BlockData × BlockData
def weightPair (j : MarkData) := copying.draw j.1 * copying.draw j.2
def makeRay (j : MarkData) := outerStep id j.1 ∘ outerStep id j.2

theorem makeRay_measurable (j : MarkData) : Measurable (makeRay j) :=
  (outerStep_measurable _ _).comp (outerStep_measurable _ _)

theorem two_steps : W.R = mix weightPair (fun j => W.R.map (makeRay j)) := by
  have step (i : BlockData) :
      W.R.map (outerStep id i) = mix copying.draw
        (fun k => W.R.map (makeRay (i,k))) := by
    calc
      _ = (mix copying.draw (fun j => W.R.map (outerStep id j))).map (outerStep id i) :=
        congrArg (Measure.map (outerStep id i)) W.front
      _ = _ := by
        rw [mix_map _ _ (outerStep_measurable _ _)]
        simp only [Measure.map_map (outerStep_measurable _ _) (outerStep_measurable _ _),makeRay]
  refine Eq.trans W.front ?_
  ext E hE
  rw [mix_apply,mix_apply]
  conv_rhs => rw [ENNReal.tsum_prod']
  simp only [step,mix_apply,weightPair,mul_assoc,ENNReal.tsum_mul_left]

def withTwo (i : GapPair) (j : MarkData) (z : Pair Bool Bool) :=
  atCut i (z.1,makeRay j z.2)

theorem withTwo_measurable (i : GapPair) (j : MarkData) : Measurable (withTwo i j) :=
  (atCut_measurable _).comp (measurable_fst.prodMk ((makeRay_measurable _).comp measurable_snd))

def layer (i : GapPair) (j : MarkData) := W.exterior.map (withTwo i j)

theorem two_markers (i : GapPair) : W.slice i = mix weightPair (layer W i) := by
  haveI prob (j) : IsProbabilityMeasure (W.R.map (makeRay j)) :=
    Measure.isProbabilityMeasure_map (makeRay_measurable _).aemeasurable
  have eq : W.exterior = mix weightPair (fun j => W.L.prod (W.R.map (makeRay j))) :=
    (congrArg (fun ν => W.L.prod ν) (two_steps W)).trans (mix_right _ _ _)
  rw [Wall.slice,eq,mix_map _ _ (atCut_measurable _)]
  congr 1
  funext j
  have join : W.L.prod (W.R.map (makeRay j)) = W.exterior.map (Prod.map id (makeRay j)) := by
    rw [←Measure.map_prod_map _ _ measurable_id (makeRay_measurable _), Measure.map_id]
  rw [join,Measure.map_map (atCut_measurable _) (measurable_id.prodMap (makeRay_measurable _))]
  rfl
end CutOverlaps.Renewal
end

/-! Swapping adjacent unlike markers only exchanges independent names, leaving both intervening words in place. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

local notation "CopyTape" => Path (Bool ⊕ Bool)
local notation "CopyRay" => Ray Bool Bool

variable (W : Wall copying)

def exchangeNames (i : GapPair) (d : MarkData) : MarkData :=
  if i.2 = [] ∧ d.1.2 = [] then ((d.2.1,d.1.2),(d.1.1,d.2.2)) else d

def reverseNames (i : GapPair) : MarkData ≃ MarkData :=
  Function.Involutive.toPerm (exchangeNames i) (by
    rintro ⟨⟨b,u⟩,⟨c,v⟩⟩
    by_cases h : i.2 = [] ∧ u = [] <;> simp [exchangeNames,h])

theorem keep_names (i : GapPair) (d : MarkData) :
    weightPair d = weightPair (reverseNames i d) := by
  change weightPair d = weightPair (exchangeNames i d)
  unfold exchangeNames
  split
  · simp only [weightPair,Model.draw]
    ring
  rfl

theorem mixed_at (i : GapPair) (d : MarkData) (z : Pair Bool Bool) :
    mixed (withTwo i d z) ↔ i.2 = [] ∧ d.1.2 = [] ∧ d.2.1 = !d.1.1 := by
  rcases i with ⟨u,_|⟨a,v⟩⟩
  · rcases d with ⟨⟨b,_|⟨a,v⟩⟩,c,r⟩
    · change (∃ e, Sum.inr (α:=Bool) b = .inr e ∧ Sum.inr (α:=Bool) c = .inr (!e)) ↔ _
      simp
    simp [mixed,withTwo,atCut,push,makeRay,outerStep,mark,cons]
  simp [mixed,withTwo,atCut,push,cons]

theorem swap_pair (i : GapPair) (d : MarkData) (z : Pair Bool Bool) :
    swap (withTwo i d z) = withTwo i (reverseNames i d) z := by
  change swap _ = withTwo i (exchangeNames i d) z
  by_cases h : i.2 = [] ∧ d.1.2 = []
  · rcases i with ⟨u,v⟩
    rcases d with ⟨⟨b,s⟩,c,t⟩
    change v = [] ∧ s = [] at h
    obtain ⟨rfl,rfl⟩ := h
    simp only [exchangeNames,and_self,if_true]
    by_cases diff : c = !b
    · have hm := (mixed_at (u,[]) ((b,[]),(c,t)) z).mpr ⟨rfl,rfl,diff⟩
      funext j
      by_cases zero : j = 0
      · subst j
        rw [swap_zero hm]
        rfl
      by_cases one : j = 1
      · subst j
        rw [swap_one hm]
        rfl
      rw [swap_off _ zero one]
      by_cases old : j < 0
      · simp [withTwo,atCut,old]
      simp only [withTwo,atCut,old,if_false]
      rw [show j.toNat = (j.toNat-2)+1+1 by omega]
      rfl
    have eq : c = b := by cases b <;> cases c <;> simp_all
    subst c
    rw [swap_fixed]
    simp [mixed_at]
  rw [exchangeNames,if_neg h,swap_fixed]
  rw [mixed_at]
  exact fun t => h ⟨t.1,t.2.1⟩

theorem swap_slice (i : GapPair) :
    (W.slice i).map swap = W.slice i := by
  rw [two_markers W]
  refine mix_permute swap_measurable (reverseNames i) _ _ (keep_names i) ?_
  intro d
  rw [layer,layer,Measure.map_map swap_measurable (withTwo_measurable _ _)]
  exact congrArg (fun f => W.exterior.map f) (funext (swap_pair i d))

theorem swap_invariant : W.law.map swap = W.law := by
  rw [Wall.law,mix_map _ _ swap_measurable]
  simp only [swap_slice]
end CutOverlaps.Renewal
end

/-! The intensity of an unlike pair is the empty-gap intensity times one half. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

local notation "CopyTape" => Path (Bool ⊕ Bool)
local notation "CopyRay" => Ray Bool Bool

variable (W : Wall copying)

theorem layer_test (i : GapPair) (d : MarkData) :
    layer W i d {x | mixed x} = if i.2 = [] ∧ d.1.2 = [] ∧ d.2.1 = !d.1.1 then 1 else 0 := by
  rw [layer,Measure.map_apply (withTwo_measurable _ _) mixed_measurable]
  have eq : withTwo i d ⁻¹' {x | mixed x} =
      {z | i.2 = [] ∧ d.1.2 = [] ∧ d.2.1 = !d.1.1} := by
    ext z
    exact mixed_at i d z
  rw [eq]
  by_cases h : i.2 = [] ∧ d.1.2 = [] ∧ d.2.1 = !d.1.1 <;> simp [h]

theorem second_marker (i : GapPair) (j : BlockData) :
    (∑' k, weightPair (j,k) * layer W i (j,k) {x | mixed x}) =
      if i.2 = [] ∧ j.2 = [] then copying.draw j * (1/2) else 0 := by
  by_cases h : i.2 = [] ∧ j.2 = []
  · rw [if_pos h,ENNReal.tsum_prod',tsum_eq_single (!j.1)]
    · simp only [layer_test,h.1,h.2,true_and,if_true,weightPair,mul_one]
      change (∑' t, copying.draw j * ((1/2) * copying.mass t)) = _
      rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,copying.mass_total,mul_one]
    intro b hb
    simp [layer_test,hb]
  have no (k : BlockData) : layer W i (j,k) {x | mixed x} = 0 := by
    rw [layer_test,if_neg]
    exact fun t => h ⟨t.1,t.2.1⟩
  simp [h,no]

theorem mixed_slice (i : GapPair) :
    W.slice i {x | mixed x} = if i.2 = [] then copying.mass [] * (1/2) else 0 := by
  rw [two_markers W,mix_apply,ENNReal.tsum_prod']
  simp_rw [second_marker]
  by_cases h : i.2 = []
  · rw [if_pos h,ENNReal.tsum_prod']
    have one (b : Bool) :
        (∑' u : List Bool, if i.2 = [] ∧ (b,u).2 = [] then
          copying.draw (b,u) * (1/2) else 0) = copying.label b * (copying.mass [] * (1/2)) := by
      simp [h,Model.draw,mul_assoc]
    simp_rw [one]
    rw [ENNReal.tsum_mul_right,copying.total,one_mul]
  simp [h]

theorem unlike : W.law.real {x | mixed x} = Copy.p 0 / (2 * Copy.m) := by
  rw [Measure.real_def,Wall.law,mix_apply,ENNReal.tsum_prod']
  have price (u : List Bool) :
      (∑' v : List Bool, copying.split (u,v) * W.slice (u,v) {x | mixed x}) =
        copying.factor * copying.mass u * (copying.mass [] * (1/2)) := by
    simp [mixed_slice,Model.split,Model.part,mul_ite]
  simp_rw [price]
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,copying.mass_total,mul_one,
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  change (ENNReal.ofReal (1/Copy.m)).toReal *
    ((ENNReal.ofReal (Copy.w [])).toReal * (1/2:ℝ≥0∞).toReal) = _
  rw [Copy.empty,ENNReal.toReal_ofReal (one_div_pos.mpr Copy.m_pos).le,
    ENNReal.toReal_ofReal (Copy.p_pos _).le]
  norm_num
  ring
end CutOverlaps.Renewal
end

/-! A nonlinear four-symbol system with equivalent cut laws, infinite shared information and strict loss of dimension from exact relations. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical ENNReal
namespace CutOverlaps.Renewal

local notation "CopyTape" => Path (Bool ⊕ Bool)
local notation "CopyRay" => Ray Bool Bool

open InformationTheory

/-- The stationarization used here is the length-biased independent block
construction. The same probability measure realizes all the conclusions.
In particular the information is about the point, after projection. -/
theorem copying_example :
    ∃ W : Wall copying,
      (∀ (n : ℕ) (v : Word (Bool ⊕ Bool) n), 0 < W.process.law.real (cylinder 0 v)) ∧
      W.law ≪ joint W.law 0 ∧
      (∀ a b : List Bool,
        W.law.real {x | beforeBit (older x) = a ∧ readFrag (Line.point maps x) = b} =
          Copy.w (a ++ b) / Copy.m) ∧
      klDiv (W.law.map (fun x => (older x,Line.point maps x)))
        ((W.law.map older).prod (W.law.map (Line.point maps))) = ∞ ∧
      W.law.map flip = W.law ∧ W.law.map swap = W.law ∧
      W.law.real {x | solitary x} = Copy.p 1 / Copy.m ∧
      W.law.real {x | mixed x} = Copy.p 0 / (2*Copy.m) ∧
      Result W.process (Copy.p 0) (Copy.p 1) Copy.m := by
  obtain ⟨W⟩ := exists_wall copying
  exact ⟨W,fun _ => W.full_support, W.reverse_cut,fragment_law W,shared W,
    flip_invariant W,swap_invariant W,isolated W,unlike W,
    example_dimension W.process W.positive (flip_invariant W) (swap_invariant W)
      (Copy.p_pos 0) (Copy.p_pos 1) Copy.m_pos (isolated W) (unlike W)⟩
end CutOverlaps.Renewal
end
