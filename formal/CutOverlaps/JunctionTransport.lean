import CutOverlaps.JunctionGraphs
import CutOverlaps.JunctionPropagation

/-! Cut after the first prescribed word. The previous word on
the spliced path comes from the independent left path, and all
future words come from the right path. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer.Plant

variable {m n k r j l : ℕ} {s t a b ε δ d : ℝ}

open Bridge
variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

variable (L : Fin (k+1) → ℕ)

def before (n : ℕ) (x : Path A) := List.ofFn (collar n x).1

def view (x : Path A) : Fin (k+1) → List A :=
  Fin.cons (before (L 0) x) (pieces (tail L) x)

theorem before_m (n : ℕ) : Measurable (before (A := A) n) :=
  (measurable_of_countable List.ofFn).comp (collar_m n).fst

theorem view_m : Measurable (view (A := A) L) :=
  (measurable_of_countable (fun z : List A × (Fin k → List A) =>
    (Fin.cons z.1 z.2 : Fin (k+1) → List A))).comp
    ((before_m _).prodMk (pieces_m _))

omit [Countable A] [MeasurableSingletonClass A] [MeasurableSpace A] in
theorem view_shift (x : Path A) : view L (shift (L 0) x) = pieces L x := by
  rw [pieces_succ,view,before]
  have e : (collar (L 0) (shift (L 0) x)).1 = block 0 (L 0) x := by
    funext i
    simp [collar,block,shift]
  rw [e]

omit [Countable A] [MeasurableSingletonClass A] [MeasurableSpace A] in
theorem view_splice (x y : Path A) :
    view L (splice 0 (x,y)) = Fin.cons (before (L 0) x) (pieces (tail L) y) := by
  simp only [view,before,collar_splice,pieces_splice]

theorem view_mean (p : Law A) (G : (Fin (k+1) → List A) → ℝ) :
    (∫ x, G (view L x) ∂p.μ) = ∫ x, G (pieces L x) ∂p.μ := by
  have e := integral_map (μ := p.μ) (p.moves (L 0)).measurable.aemeasurable
    (((measurable_of_countable G).comp (view_m L)).aestronglyMeasurable)
  rw [(p.moves _).map_eq] at e
  simpa only [Function.comp_apply,view_shift] using e

theorem spell_mean (p : Law A) (n : ℕ) (F : List A → ℝ) :
    (∫ w, F w ∂spell p n) = ∫ x, F (List.ofFn (block 0 n x)) ∂p.μ := by
  rw [spell,integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable F).aestronglyMeasurable,source_mean]

theorem spell_before (p : Law A) (n : ℕ) (F : List A → ℝ) :
    (∫ w, F w ∂spell p n) = ∫ x, F (before n x) ∂p.μ := by
  rw [spell,integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable F).aestronglyMeasurable,←previous_mean]
  rfl

variable [Nonempty A]
omit [Countable A] [MeasurableSingletonClass A] [MeasurableSpace A]

theorem before_rim (h : r ≤ n) (x : Path A) :
    (rim r (before n x)).2 = (collar r x).1 := by
  rw [before,rim_ofFn h,edge_previous]

theorem first_rim (h : r ≤ L 0) (x : Path A) :
    (rim r (pieces L x 0)).1 = (collar r x).2 := by
  rw [pieces,offset_zero,rim_ofFn h]
  rfl

end CutOverlaps.History.Junction.Layer.Plant
end

/-! A single successful junction pays a factor of one quarter.
All integrals are against the original independent halves. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer.Plant

variable {m n k r j l : ℕ} {s t a b ε δ d : ℝ}

open Bridge
variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

variable [Nonempty A]

variable {z : Seam p r ε} {G : (Fin (k+1+1) → List A) → ℝ}

theorem charge (L : Fin (k+1+1) → ℕ) (width : ∀ i, r ≤ L i)
    (g : Funded z G) :
    (1/4:ℝ) * (∫ x, project p (L 0) G (pieces (tail L) x) ∂p.μ) ≤
      (∫ x, G (pieces L x) ∂p.μ) + ε := by
  let H := fun v : Path A × Path A => G (view L (splice 0 v))
  let D := fun v : Path A × Path A => z.h (collar r v.1).1 (collar r v.2).2
  let R := fun v => D v * H v
  have m := (measurable_of_countable G).comp (view_m L)
  have mh : Measurable H := m.comp (measurable_splice 0)
  have md : Measurable D := (measurable_of_countable (Function.uncurry z.h)).comp
    (((collar_m _).fst.comp measurable_fst).prodMk ((collar_m _).snd.comp measurable_snd))
  have ih : Integrable H (p.μ.prod p.μ) := Seam.bound_int mh
    (fun _ => (g.unit _).1) (fun _ => (g.unit _).2)
  have ir : Integrable R (p.μ.prod p.μ) := Seam.bound_int (md.mul mh)
    (fun _ => mul_nonneg (z.nn _ _) (g.unit _).1)
    (fun _ => (mul_le_of_le_one_right (z.nn _ _) (g.unit _).2).trans (z.high _ _))
  have point (v) : (1/4:ℝ)*H v ≤ R v := by
    obtain ⟨x,y⟩ := v
    have h := g.pays (before (L 0) x) (pieces (tail L) y)
    rw [before_rim (width _),first_rim (tail L) (width _)] at h
    simpa only [R,D,H,view_splice] using h
  have le := integral_mono (ih.const_mul (1/4:ℝ)) ir point
  rw [integral_const_mul,integral_prod_symm _ ih,integral_prod_symm _ ir] at le
  have first (y : Path A) : (∫ x, H (x,y) ∂p.μ) =
      project p (L 0) G (pieces (tail L) y) := by
    rw [project,spell_before]
    simp only [H,view_splice]
  simp only [first] at le
  refine le.trans ?_
  rw [←view_mean]
  have c := (abs_le.mp (z.comparison m (fun _ => g.unit _))).1
  change -ε ≤ (∫ x, G (view L x) ∂p.μ) - (∫ y, ∫ x, R (x,y) ∂p.μ ∂p.μ) at c
  linarith only [c]

end CutOverlaps.History.Junction.Layer.Plant
end

/-! At a single word the independent law equals the original one. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer.Plant

variable {m n k r j l : ℕ} {s t a b ε δ d : ℝ}

open Bridge
variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

theorem solo (p : Law A) (L : Fin 1 → ℕ) {G : (Fin 1 → List A) → ℝ} (g : UnitTest G) :
    (∫ w, G w ∂independent p L) = ∫ x, G (pieces L x) ∂p.μ := by
  have e (a : List A) (w : Fin 0 → List A) : G (Fin.cons a w) = G (fun _ => a) := by
    congr 1
    funext i
    rw [show i = 0 by omega,Fin.cons_zero]
  rw [independent,pi_head _ g]
  simp only [e,integral_const,probReal_univ,one_smul]
  rw [spell_mean]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [pieces_succ,e]

end CutOverlaps.History.Junction.Layer.Plant
end

/-! A uniform estimate for arbitrarily many unequal adjacent
pieces. No product of possibly unbounded cut densities occurs. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer.Plant

variable {m n k r j l : ℕ} {s t a b ε δ d : ℝ}

open Bridge
variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

variable [Nonempty A]

variable {z : Seam p r ε} {G : (Fin (k+1) → List A) → ℝ}

theorem transport (pe : 0 ≤ ε) (L : Fin (k+1) → ℕ) (width : ∀ i, r ≤ L i)
    (g : Funded z G) :
    (1/4:ℝ)^k * (∫ w, G w ∂independent p L) ≤
      (∫ x, G (pieces L x) ∂p.μ) + k * ε := by
  induction k with
  | zero => simp [solo p L g.unit]
  | succ k ih =>
    have h := ih (tail L) (fun _ => width _) (g.projected (L 0))
    have c := charge L width g
    rw [project_mean _ _ g.unit,pow_succ',Nat.cast_succ]
    have e : 0 ≤ (k:ℝ)*ε := mul_nonneg (Nat.cast_nonneg _) pe
    linarith only [h,c,e]

def combined (w : Fin k → List A) := (List.ofFn w).flatten

def trouble (z : Seam p r ε) (B : Set (List A)) :=
  {w : Fin k → List A | completeEdges z w ∧ combined w ∈ B}

theorem trouble_bound (z : Seam p r ε) (pe : 0 ≤ ε) (L : Fin (k+1) → ℕ)
    (width : ∀ i, r ≤ L i) (B : Set (List A)) :
    (1/4:ℝ)^k * (independent p L).real (trouble z B) ≤
      (spell p (∑ i, L i)).real B + k * ε := by
  let G := test (trouble (k := k+1) z B)
  have g : Funded z G := by
    refine ⟨unit_test _,?_⟩
    intro w hw
    by_cases h : w ∈ trouble z B
    · exact h.1
    exact (hw (by simp [G,test,h])).elim
  rw [←test_mean,←test_mean,spell_mean]
  apply (transport pe L width g).trans
  apply add_le_add_left
  have h : Integrable (fun x => G (pieces L x)) p.μ :=
    Seam.bound_int ((measurable_of_countable G).comp (pieces_m L))
      (fun _ => (g.unit _).1) (fun _ => (g.unit _).2)
  have b : Integrable (fun x => test B (List.ofFn (block 0 (∑ i, L i) x))) p.μ :=
    Seam.bound_int ((measurable_of_countable (fun w => test B (List.ofFn w))).comp
      (measurable_block _ _)) (fun _ => (unit_test B _).1) (fun _ => (unit_test B _).2)
  apply integral_mono h b
  intro x
  by_cases h : pieces L x ∈ trouble z B
  · have v : List.ofFn (block 0 (∑ i, L i) x) ∈ B := (flatten_pieces L x) ▸ h.2
    simp [G,test,h,v]
  exact (show G (pieces L x) = 0 by simp [G,test,h]).le.trans (unit_test B _).1

end CutOverlaps.History.Junction.Layer.Plant
end

/-! A union bound over all permutations. Each order uses its
own vector of lengths with the same total. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer.Plant

variable {m n k r j l : ℕ} {s t a b ε δ d : ℝ}

open Bridge
variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

variable [Nonempty A]

def erased (z : Seam p r ε) (B : Set (List A)) :=
  ⋃ σ : Equiv.Perm (Fin k), (fun w => w ∘ σ) ⁻¹' trouble z B

theorem erase_cost (z : Seam p r ε) (pe : 0 ≤ ε) (L : Fin (k+1) → ℕ)
    (width : ∀ i, r ≤ L i) (B : Set (List A)) :
    (1/4:ℝ)^k * (independent p L).real (erased z B) ≤
      Fintype.card (Equiv.Perm (Fin (k+1))) * ((spell p (∑ i, L i)).real B + k * ε) := by
  unfold erased
  apply le_trans (mul_le_mul_of_nonneg_left (measureReal_iUnion_fintype_le _)
    (by positivity : (0:ℝ) ≤ (1/4:ℝ)^k))
  rw [Finset.mul_sum]
  let C := (spell p (∑ i, L i)).real B + k * ε
  have eq : (Fintype.card (Equiv.Perm (Fin (k+1))) : ℝ) * C =
      ∑ _ : Equiv.Perm (Fin (k+1)), C := by simp
  rw [eq]
  apply Finset.sum_le_sum
  intro σ _
  rw [(reorder p L σ).measureReal_preimage (measurable _).nullMeasurableSet]
  have h := trouble_bound z pe (L ∘ σ) (fun _ => width _) B
  simpa only [C,Function.comp_apply,Equiv.sum_comp] using h

omit [Nonempty A] in
theorem witness {X : Type*} [MeasurableSpace X] [Countable X]
    {μ : Measure X} [IsProbabilityMeasure μ] {S T : Set X} (h : μ.real T < μ.real S) :
    ∃ x, μ {x} ≠ 0 ∧ x ∈ S ∧ x ∉ T := by
  by_contra! no
  have le : S ≤ᶠ[ae μ] T := ae_iff_of_countable.mpr (fun x hx => no x hx)
  exact h.not_ge (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae le))

theorem avoid {z : Seam p r ε} {P : Fin k → List A → Prop} {L : Fin k → ℕ}
    {B : Set (List A)} (h : (independent p L).real (erased z B) <
      (independent p L).real (fits z P)) :
    ∃ w : Fin k → List A, (∀ i, (w i).length = L i) ∧
      (∀ i, P i (w i)) ∧ ∀ σ : Equiv.Perm (Fin k), combined (w ∘ σ) ∉ B := by
  obtain ⟨w,live,⟨ok,edges⟩,good⟩ := witness h
  refine ⟨w,lengths live,ok,fun σ no => good (mem_iUnion.mpr ⟨σ,?_⟩)⟩
  exact ⟨perm_edges edges σ,no⟩

end CutOverlaps.History.Junction.Layer.Plant
end

/-! Enlarge a permutation by fixing the first and last positions. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer.Plant

variable {m n k r j l : ℕ} {s t a b ε δ d : ℝ}

variable {X : Type*}

def mid (i : Fin k) : Fin (k+2) := i.castSucc.succ

def rear (k : ℕ) : Fin (k+2) := (Fin.last k).succ

def frame (a : X) (x : Fin k → X) (b : X) : Fin (k+2) → X :=
  Fin.cons a (Fin.snoc x b)

@[simp] theorem frame_zero (a : X) (x : Fin k → X) (b : X) : frame a x b 0 = a := by
  simp [frame]

@[simp] theorem frame_mid (a : X) (x : Fin k → X) (b : X) (i : Fin k) :
    frame a x b (mid i) = x i := by simp [frame,mid]

@[simp] theorem frame_rear (a : X) (x : Fin k → X) (b : X) :
    frame a x b (rear k) = b := by simp [frame,rear]

theorem frame_cases {P : Fin (k+2) → Prop} (front : P 0)
    (inside : ∀ i, P (mid i)) (back : P (rear k)) : ∀ i, P i :=
  Fin.cases front (Fin.lastCases back inside)

def extend (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k+2)) where
  toFun := frame 0 (mid ∘ σ) (rear k)
  invFun := frame 0 (mid ∘ σ.symm) (rear k)
  left_inv := frame_cases (by simp) (fun _ => by simp) (by simp)
  right_inv := frame_cases (by simp) (fun _ => by simp) (by simp)

theorem order (w : Fin (k+2) → List X) (σ : Equiv.Perm (Fin k)) :
    combined (w ∘ extend σ) =
      w 0 ++ (List.ofFn ((w ∘ mid) ∘ σ)).flatten ++ w (rear k) := by
  rw [combined,List.ofFn_succ,List.ofFn_succ' (n := k)]
  simp [List.concat_eq_append,extend,mid,rear,frame,Function.comp_def]

end CutOverlaps.History.Junction.Layer.Plant
end

/-! A common positive budget, independent of the required lengths,
works for every order including permutations of the exterior
pieces. No subsequence of common block lengths is needed. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer.Plant

variable {m n k r j l : ℕ} {s t a b ε δ d : ℝ}

open Bridge
variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

variable [Nonempty A]

theorem tolerance {C D : ℝ} (pc : 0 < C) (pd : 0 < D) (k : ℕ) :
    ∃ t ε : ℝ, 0 < t ∧ 0 < ε ∧ ε ≤ 1/4 ∧ C * (t + k*ε) < D := by
  let t := D / (4*C)
  have pt : 0 < t := by unfold t; positivity
  let ε := min (1/4) (t/((k:ℝ)+1))
  have pe : 0 < ε := lt_min (by norm_num) (by positivity)
  have h : ε * ((k:ℝ)+1) ≤ t :=
    (le_div_iff₀ (by positivity : 0 < (k:ℝ)+1)).mp (min_le_right _ _)
  refine ⟨t,ε,pt,pe,min_le_left _ _,?_⟩
  have e : t * (4*C) = D := div_mul_cancel₀ _ (by positivity)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (show t + k*ε ≤ t+t by linarith) pc.le)
  linarith

omit [Nonempty A] in
theorem lift_test (p : Law A) (T : Set (Word A n)) :
    ∃ B : Set (List A), (spell p n).real B ≤ (source p n).real T ∧
      ∀ w, w ∉ B → ∃ v : Word A n, v ∉ T ∧ List.ofFn v = w := by
  let B := {w : List A | ¬ ∃ v : Word A n, v ∉ T ∧ List.ofFn v = w}
  refine ⟨B,?_,fun _ h => not_not.mp h⟩
  rw [spell,map_measureReal_apply (measurable_of_countable _) (measurable _)]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro v hv
  by_contra no
  exact hv ⟨v,no,rfl⟩

theorem orders (p : Law A) (P : Fin (k+1) → List A → Prop) (hp : ∀ i, Lands p (P i)) :
    ∃ t : ℝ, 0 < t ∧ ∀ N, ∃ n : ℕ, 2*N ≤ n ∧ 0 < n ∧
      ∀ T : Set (Word A n), (source p n).real T ≤ t →
        ∃ w : Fin (k+1) → List A, (∀ i, N ≤ (w i).length) ∧ (∀ i, P i (w i)) ∧
          ∀ σ : Equiv.Perm (Fin (k+1)), ∃ v : Word A n,
            v ∉ T ∧ List.ofFn v = combined (w ∘ σ) := by
  obtain ⟨η,pη,many⟩ := supply P p (Nat.succ_pos k) hp
  let C := (Fintype.card (Equiv.Perm (Fin (k+1))) : ℝ)
  have pc : 0 < C := by unfold C; positivity
  have pw : 0 < (1/4:ℝ)^k := by positivity
  obtain ⟨t,ε,pt,pe,small,cost⟩ := tolerance pc (mul_pos pw pη) k
  obtain ⟨r,⟨z⟩⟩ := (seams p pe).exists
  refine ⟨t,pt,?_⟩
  intro N
  obtain ⟨L,width,big,mass⟩ := many z small (2*N+1)
  have long := (big 0).trans (Finset.single_le_sum
    (f := L) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  refine ⟨∑ i, L i,by omega,by omega,?_⟩
  intro T cheap
  obtain ⟨B,le,good⟩ := lift_test p T
  have less : (independent p L).real (erased z B) < (independent p L).real (fits z P) := by
    apply lt_of_mul_lt_mul_left _ pw.le
    apply lt_of_le_of_lt (erase_cost z pe.le L width B)
    exact (mul_le_mul_of_nonneg_left (add_le_add_left (le.trans cheap) _) pc.le).trans_lt
      (cost.trans_le (mul_le_mul_of_nonneg_left mass pw.le))
  obtain ⟨w,len,ok,yes⟩ := avoid less
  refine ⟨w,fun i => ?_,ok,fun σ => good _ (yes σ)⟩
  rw [len]
  exact le_trans (by omega : N ≤ 2*N+1) (big i)

end CutOverlaps.History.Junction.Layer.Plant
end

/-! Simultaneous insertion between fixed long exterior words.
Use two more copies of the first one-block target to obtain the
exterior pieces. These are kept fixed in the conclusion. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A : Type*} [MeasurableSpace A]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable A] [MeasurableSingletonClass A]
variable (p : Law A) {P Q : Property A}

open Plant

theorem simultaneous {k : ℕ} (hk : 0 < k) (P : Fin k → List A → Prop)
    (hp : ∀ i, Lands p (P i)) : Simultaneous p P := by
  obtain ⟨x,_⟩ := (show ∀ᵐ _x ∂p.μ, True from Eventually.of_forall fun _ => trivial).exists
  letI : Nonempty A := ⟨x 0⟩
  let a : Fin k := ⟨0,hk⟩
  let Q := frame (P a) P (P a)
  have hq : ∀ i, Lands p (Q i) := by
    refine frame_cases ?_ ?_ ?_
    · simpa only [Q,frame_zero] using hp a
    · intro i
      simpa only [Q,frame_mid] using hp i
    simpa only [Q,frame_rear] using hp a
  obtain ⟨t,pt,all⟩ := orders p Q hq
  refine ⟨t,pt,?_⟩
  intro r
  obtain ⟨n,long,pn,choose⟩ := all r
  refine ⟨n,long,pn,?_⟩
  intro T small
  obtain ⟨w,len,ok,yes⟩ := choose T small
  refine ⟨w 0,w (rear k),w ∘ mid,len _,len _,?_,?_⟩
  · intro i
    simpa only [Q,frame_mid,Function.comp_apply] using ok (mid i)
  intro σ
  simpa only [order] using yes (extend σ)

end CutOverlaps.History.Junction.Layer
end
