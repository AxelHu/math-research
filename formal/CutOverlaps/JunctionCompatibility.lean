import CutOverlaps.JunctionForwardCost
import CutOverlaps.JunctionLabels
import CutOverlaps.JunctionOccupancy
import CutOverlaps.JunctionPanels
import CutOverlaps.JunctionSpeed

/-! Turn the test errors into conditional estimates on retained atoms. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Panel
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode Cells
open Components
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit
open Collect Aim Flight Similarities Ledger
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o : E}
    {j h n g k b : ℕ} {C ζ P δ κ a r : ℝ} {M : Finset (List A)}
    {ν : Measure (Word A g)} {G : Set (Word A n)} {w : Path A → Word A n}
    {μ : Measure (Path A)} {U : Set (Signal.SeenPoint A E)}
    [Countable A] [MeasurableSingletonClass A]

omit [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] in
theorem price (M : Finset (List A)) : ∃ r : ℝ, 0 < r ∧ testRate M r ≤ 1/2 := by
  let c : ℝ := (box M).card
  have nn : 0 ≤ c := Nat.cast_nonneg _
  refine ⟨1/(4*(c+1)),by positivity,?_⟩
  change 2*c * (1/(4*(c+1))) ≤ 1/2
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

theorem allowed [BorelSpace E] (m : Signal.readable U) (S : Similarities A E)
    (W : Submodule ℝ E) (n k : ℕ) :
    Allowed (Collect.observed S W n k) (Collect.observed S W n k ⁻¹' U) := by
  refine ⟨?_,fun x y e => by simp only [mem_preimage,e]⟩
  have eq : Collect.observed S W n k ⁻¹' U =
      ⋃ l : List A, {x | chunk k (shift n x) = l} ∩ (S.project W ⁻¹' {z | (l,z) ∈ U}) := by
    ext x
    simp [Collect.observed]
  rw [eq]
  exact MeasurableSet.iUnion fun l => ((measurable_shift _)
    (chunk_m k (fun z => z = l))).inter (S.project_m _ (m l))

variable (l : Label p S W b ν M C ζ G μ w P)
include l

theorem hit [BorelSpace E] [IsFiniteMeasure μ] (x : Path A) (hj : off C (Collect.span b g) ≤ j)
    (pr : 0 < r) (cost : testRate M r ≤ 1/2) (m : Signal.readable U)
    (h : ∀ q ∈ box M, Signal.fee p ν S W j (List.ofFn (w x)) q Uᶜ ≤ r) :
    1/2 * μ.real ((labels l.m l.l id).atPoint x) ≤
      μ.real ((labels l.m l.l id).atPoint x ∩ (Collect.observed S W n (Collect.span b g) ⁻¹' U)) := by
  have fail := l.costs _ (mem_range_self x) _ hj Uᶜ (fun G => (m G).compl) _ pr.le h
  let T := {y | w y = w x}
  let D := Collect.observed S W n (Collect.span b g) ⁻¹' U
  have eq : μ.real (T ∩ D) + μ.real (T ∩ Dᶜ) = μ.real T :=
    measureReal_inter_add_diff (allowed m S W n _).1
  change μ.real (T ∩ Dᶜ) ≤ testRate M r * μ.real T at fail
  change 1/2*μ.real T ≤ μ.real (T ∩ D)
  linarith only [eq,fail,mul_le_mul_of_nonneg_right cost (measureReal_nonneg (μ:=μ) (s:=T))]

theorem miss (x : Path A) (hj : off C (Collect.span b g) ≤ j)
    (pr : 0 < r) (cost : testRate M r ≤ 1/2) (m : Signal.readable U)
    (h : ∀ q ∈ box M, Signal.fee p ν S W j (List.ofFn (w x)) q U ≤ r*tolerance (a+a)) :
    μ.real ((labels l.m l.l id).atPoint x ∩ (Collect.observed S W n (Collect.span b g) ⁻¹' U))
      ≤ tolerance (a+a) * μ.real ((labels l.m l.l id).atPoint x) := by
  apply (l.costs _ (mem_range_self x) _ hj U m _ (mul_pos pr (tolerance_pos _)).le h).trans
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  rw [testRate,←mul_assoc]
  exact mul_le_of_le_one_left (tolerance_pos _).le (show testRate M r ≤ 1 by linarith only [cost])

end CutOverlaps.History.Junction.Panel
end

/-! Take the image of the competing points in the finite word table. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Panel
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode Cells
open Components
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit
open Collect Aim Flight Similarities Ledger
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o : E}
    {j h n g k b : ℕ} {C ζ P δ κ a r : ℝ} {M : Finset (List A)}
    {ν : Measure (Word A g)} {G : Set (Word A n)} {w : Path A → Word A n}
    {μ : Measure (Path A)} {U : Set (Signal.SeenPoint A E)}
    [Countable A] [MeasurableSingletonClass A]

variable [IsFiniteMeasure μ] [BorelSpace E] {D : Set (Path A)} {c : ℝ}
    {near far : Path A → Path A → Prop}

theorem cases (l : Label p S W b ν M C ζ G μ w P)
    (sig : Signal.Works p S W e o (box M) ν c δ a r h)
    (hj : off C (Collect.span b g) ≤ j) (pr : 0 < r) (pc : testRate M r ≤ 1/2)
    (base : ∀ x ∈ D, ∀ y ∈ D,
      Signal.near S p W o c j (List.ofFn (w x)) (List.ofFn (w y)))
    (fine : ∀ x ∈ D, ∀ y ∈ D, near x y →
      Signal.near S p W o c (j+h) (List.ofFn (w x)) (List.ofFn (w y)))
    (sep : ∀ x y, Rare.apart near far x y →
      Signal.visible S p W e o δ j h (List.ofFn (w x)) (List.ofFn (w y))) :
    Cases μ (labels l.m l.l id) (Collect.observed S W n (Collect.span b g)) D a near far := by
  intro s sub cap x hx
  let bad := s.filter (Rare.apart near far x)
  let T := bad.image (fun y => List.ofFn (w y))
  have size : T.card ≤ s.card :=
    Finset.card_image_le.trans (Finset.card_filter_le ..)
  have low : (T.card:ℝ)*tolerance a ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (tolerance_pos _).le).trans cap
  have conditions (u : List A) (hu : u ∈ T) :
      Signal.near S p W o c j (List.ofFn (w x)) u ∧
      Signal.visible S p W e o δ j h (List.ofFn (w x)) u := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨ys,gap⟩ := Finset.mem_filter.mp hy
    exact ⟨base _ (sub hx) _ (sub ys),sep x y gap⟩
  obtain ⟨U,m,bound⟩ := sig j _ T low conditions
  refine ⟨_,allowed m S W n (Collect.span b g),?_,?_⟩
  · intro z hz nz
    exact hit l z hj pr pc m (fun q hq => (bound q hq).1 _ (fine _ (sub hx) _ hz nz).symm)
  intro y hy ap z hz nz
  have mem : List.ofFn (w y) ∈ T := Finset.mem_image.mpr
    ⟨y,Finset.mem_filter.mpr ⟨hy,ap⟩,rfl⟩
  exact miss l z hj pr pc m (fun q hq => (bound q hq).2 _ mem _ (fine _ (sub hy) _ hz nz).symm)

end CutOverlaps.History.Junction.Panel
end

/-! Room for entropy and the initial reading level on the quadratic subsequence. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Panel
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode Cells
open Components
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit
open Collect Aim Flight Similarities Ledger
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o : E}
    {j h n g k b : ℕ} {C ζ P δ κ a r : ℝ} {M : Finset (List A)}
    {ν : Measure (Word A g)} {G : Set (Word A n)} {w : Path A → Word A n}
    {μ : Measure (Path A)} {U : Set (Signal.SeenPoint A E)}
    [Countable A] [MeasurableSingletonClass A]

variable {i : ℕ} {ε β : ℝ}

theorem stride (pk : 0 < κ) :
    ∃ m : ℕ, 0 < m ∧ Even m ∧ 16 ≤ κ * m := by
  obtain ⟨u,big⟩ := exists_nat_gt (16/κ)
  have pos : 0 < u := by exact_mod_cast (div_pos (by norm_num : (0:ℝ)<16) pk).trans big
  refine ⟨u+u,by omega,⟨u,rfl⟩,?_⟩
  rw [Nat.cast_add]
  linarith only [(div_lt_iff₀ pk).mp big]

theorem long (pi : 0 < i) : Tendsto (fun g : ℕ => g*g*i) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop n,eventually_gt_atTop 0] with g gn gp
  exact gn.trans ((Nat.le_mul_of_pos_right _ gp).trans (Nat.le_mul_of_pos_right _ pi))

theorem cheap (pi : 0 < i) (pe : 0 < ε) (c d : ℝ) (pd : 0 ≤ d) :
    ∀ᶠ g : ℕ in atTop, c*g+d ≤ ε*((g*g*i:ℕ):ℝ) := by
  filter_upwards [Book.absorbs pe (c+d),eventually_ge_atTop 1] with g le hi
  have h : 1 ≤ (g:ℝ) := by exact_mod_cast hi
  have li : (g:ℝ)*g ≤ ((g*g*i:ℕ):ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right (g*g) pi
  linarith only [mul_le_mul_of_nonneg_left li pe.le,mul_le_mul_of_nonneg_left h pd,
    mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α:=ℝ) g)]

theorem lengths (pi : 0 < i) (pe : 0 < ε) (pb : 0 < β) (pc : 0 < C) (b : ℕ) :
    ∀ᶠ g : ℕ in atTop, (Collect.span b g:ℝ) ≤ β*((g*g*i:ℕ):ℝ) ∧
      (off C (Collect.span b g):ℝ) ≤ ε*((g*g*i:ℕ):ℝ) := by
  have pl := Real.log_pos (by norm_num : (1:ℝ)<4)
  filter_upwards [cheap pi pb 2 (3*b) (by positivity),
    cheap pi pe (2*C/Real.log 4) (3*b*C/Real.log 4+1) (by positivity)] with g u v
  have eq : (Collect.span b g:ℝ) = 2*g+3*b := by
    unfold Collect.span
    push_cast
    ring
  refine ⟨eq.trans_le u,?_⟩
  unfold Collect.off
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  rw [eq]
  exact le_trans (le_of_eq (by ring)) v

end CutOverlaps.History.Junction.Panel
end

/-! A summary cell gives both exact equalities needed to compare the moving coordinates. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Panel
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode Cells
open Components
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit
open Collect Aim Flight Similarities Ledger
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o : E}
    {j h n g k b : ℕ} {C ζ P δ κ a r : ℝ} {M : Finset (List A)}
    {ν : Measure (Word A g)} {G : Set (Word A n)} {w : Path A → Word A n}
    {μ : Measure (Path A)} {U : Set (Signal.SeenPoint A E)}
    [Countable A] [MeasurableSingletonClass A]
variable [Nonempty A] {i t : ℕ} {D : Finset (Word A i)}
    {v : Path A → Word A (t*i)} {x y : Path A}

omit [Countable A] [MeasurableSingletonClass A] in
theorem nearby (stable : S.stable p W)
    (same : Ledger.summary (Contact.marker S e) D (v x) =
      Ledger.summary (Contact.marker S e) D (v y))
    (dist : Weave.close (Ledger.moving S p W e o (Aim.plane S e W) v)
      (Ledger.fixed S e o (Aim.plane S e W) v) j x y) :
    Signal.near S p W o (Ledger.stretch K) j (List.ofFn (v x)) (List.ofFn (v y)) := by
  let F := Aim.plane S e W
  have sub : ArcTest.chart e W ≤ F := Rotor.below _ _
  have inv : invariant (Contact.marker S e) F :=
    (CompactTurn.carries _).plane (ArcTest.chart_inv e stable)
  have act := Ledger.action_of_summary sub inv (ArcTest.still _ _) same p
  have ratio := Ledger.ratio_of_summary same
  exact ⟨ratio,Ledger.compare_close sub ratio act dist⟩

end CutOverlaps.History.Junction.Panel
end

/-! Packet tests at one half-stage in the joint moving and fixed mesh. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Panel
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode Cells
open Components
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit
open Collect Aim Flight Similarities Ledger
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o : E}
    {j h n g k b : ℕ} {C ζ P δ κ a r : ℝ} {M : Finset (List A)}
    {ν : Measure (Word A g)} {G : Set (Word A n)} {w : Path A → Word A n}
    {μ : Measure (Path A)} {U : Set (Signal.SeenPoint A E)}
    [Countable A] [MeasurableSingletonClass A]
variable [Nonempty A] [BorelSpace E] [IsFiniteMeasure μ] {i t : ℕ} {D : Finset (Word A i)}
    {v : Path A → Word A (t*i)} {T : Set (Word A (t*i))} {I : Set (Path A)}
    {R O : Cells (Path A)}

theorem stage (stable : S.stable p W)
    (l : Label p S W b ν M C ζ T μ v P) (hj : off C (Collect.span b g) ≤ j)
    (pr : 0 < r) (pc : testRate M r ≤ 1/2)
    (sig : Signal.Works p S W e o (box M) ν (Ledger.stretch K) δ a r h)
    (room : (a+a)+(a+a)+2 ≤ δ/4*h) (small : (a+a)+(a+a)+2 ≤ (h:ℝ)+h)
    (sum : R.refines (labels l.m l.l (Ledger.summary (Contact.marker S e) D)))
    (cl : Weave.cluster R (Ledger.moving S p W e o (Aim.plane S e W) v)
      (Ledger.fixed S e o (Aim.plane S e W) v) j I) :
    Cases μ (labels l.m l.l id) (Collect.observed S W (t*i) (Collect.span b g)) I a
      (fun x y => y ∈ I ∧ Weave.close (Ledger.moving S p W e o (Aim.plane S e W) v)
        (Ledger.fixed S e o (Aim.plane S e W) v) (j+h) x y)
      (Ledger.far (Ledger.moving S p W e o (Aim.plane S e W) v) j a) := by
  have same (x) (hx : x ∈ I) (y) (hy : y ∈ I) :
      Ledger.summary (Contact.marker S e) D (v x) =
      Ledger.summary (Contact.marker S e) D (v y) :=
    (labels_at _ _ _ y x).mp (sum y (cl _ hy _ hx).1)
  apply cases l sig hj pr pc
  · exact fun x hx y hy => nearby stable (same x hx y hy) (cl x hx y hy).2
  · exact fun x hx y hy c => nearby stable (same x hx y hy) c.2
  · rintro x y ⟨u,z,xu,yz,f⟩
    exact Aim.apart xu.2 yz.2 f room small

end CutOverlaps.History.Junction.Panel
end

/-! One finite observation answers all admissible even windows. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Panel
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode Cells
open Components
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit
open Collect Aim Flight Similarities Ledger
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o : E}
    {j h n g k b : ℕ} {C ζ P δ κ a r : ℝ} {M : Finset (List A)}
    {ν : Measure (Word A g)} {G : Set (Word A n)} {w : Path A → Word A n}
    {μ : Measure (Path A)} {U : Set (Signal.SeenPoint A E)}
    [Countable A] [MeasurableSingletonClass A]
variable [Nonempty A] [BorelSpace E] [IsFiniteMeasure μ] {i t : ℕ} {D : Finset (Word A i)}
    {v : Path A → Word A (t*i)} {T : Set (Word A (t*i))} {I : Set (Path A)}
    {R O : Cells (Path A)}

variable [IsProbabilityMeasure ν] {B : ℝ} {d m u : ℕ} {low : ℝ}

theorem local_tests (stable : S.stable p W)
    (l : Label p S W b ν M C ζ T μ v P) (pr : 0 < r) (pc : testRate M r ≤ 1/2)
    (ready : ∀ h ≥ u, Signal.Ready p S W e o (box M) (Ledger.stretch K) r δ κ B h)
    (fit : Signal.Fit S e B d m (t*i) ν)
    (room : ((u+u:ℕ):ℝ) ≤ m*low)
    (ad : Admits μ (labels l.m l.l id) O (Collect.observed S W (t*i) (Collect.span b g))
      κ (Levels.window d m (t*i)))
    (sum : R.refines (labels l.m l.l (Ledger.summary (Contact.marker S e) D))) :
    Ledger.localTests μ (labels l.m l.l id) O R
      (Ledger.moving S p W e o (Aim.plane S e W) v) (Ledger.fixed S e o (Aim.plane S e W) v)
      (t*i) d (off C (Collect.span b g)) m κ low := by
  intro j hj L even large small I cl _
  obtain ⟨h,rfl⟩ := even
  have ge : u+u ≤ h+h := by exact_mod_cast (room.trans large.le)
  obtain ⟨length,shrink,τ,tests,pn,prec⟩ := fit h small
  obtain ⟨left,right,works⟩ := ready h (by omega)
  apply ad.packets small
  rw [show (h+h)/2 = h by omega]
  exact stage stable l hj pr pc (works length shrink tests pn prec) left right sum cl

end CutOverlaps.History.Junction.Panel
end

/-! Realize all the observation hypotheses on the original path space, with one sample before the roots and shifts are chosen. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Panel
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode Cells
open Components
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit
open Collect Aim Flight Similarities Ledger
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o : E}
    {j h n g k b : ℕ} {C ζ P δ κ a r : ℝ} {M : Finset (List A)}
    {ν : Measure (Word A g)} {G : Set (Word A n)} {w : Path A → Word A n}
    {μ : Measure (Path A)} {U : Set (Signal.SeenPoint A E)}
    [Countable A] [MeasurableSingletonClass A]

variable [Nonempty A] [BorelSpace E] {N : ℕ}

theorem supply (data : IntegrableWords p S) (c : WordCode p S N) (w : S.stable p W)
    (arc : Flight.ArcTest S p W) (po : o ∈ S.carrier p) (e : E ≃ₗᵢ[ℝ] Space K) :
    Supply c W e o (Aim.plane S e W) := by
  intro ζ pζ sz
  let ξ := ζ/226
  have px : 0 < ξ := by unfold ξ; positivity
  obtain ⟨b,C,M,gap,pc,short⟩ := Collect.prepare data px
  obtain ⟨r,pr,rate⟩ := price M
  obtain ⟨δ,κ,A₀,_,pk,pA,all⟩ := Signal.prepare data po w arc e (box M)
    (Ledger.stretch_one K) pr
  obtain ⟨u,ready⟩ := eventually_atTop.1 all
  obtain ⟨m,pm,even,mk⟩ := stride pk
  let low : ℝ := max 32 ((u+u:ℕ):ℝ)
  have room : ((u+u:ℕ):ℝ) ≤ m*low := (le_max_right _ _).trans
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ m from pm)))
  refine ⟨ξ,px,fun B pb => ?_⟩
  obtain ⟨L,pL,floor⟩ := Collect.floor_rate pb
  refine ⟨L,pL,fun ε pe => ?_⟩
  obtain ⟨β,pβ,budget⟩ := Ledger.budget data w pe
  refine ⟨κ,m,low,pk,pm,even,mk,le_max_left _ _,?_⟩
  intro i pi D d l
  have freq := Signal.schedule data e pA i d m
  refine (freq.and_eventually (((long pi).eventually budget).and (lengths pi pe pβ pc b))).mono ?_
  rintro g ⟨⟨ν,pν,dom,fit⟩,bound,len,offset⟩ G color chosen
  let n := g*g*i
  let k := Collect.span b g
  obtain ⟨μ,pμ,v,P,x⟩ := Collect.label W gap dom chosen.1 chosen.2.1 (short n g)
    (show 226*ξ ≤ ζ by unfold ξ; linarith only) sz
  let Z := Collect.observed S W n k
  obtain ⟨O,reads,ad⟩ := Panel.finite μ (labels x.m x.l id) Z κ (Levels.window d m n)
  refine ⟨Path A,inferInstance,μ,pμ,O,v,x.m,x.l,P,Collect.off C k,x.high,x.word,x.chosen,
    offset,x.floor chosen (floor n),?_⟩
  intro R refineR _ summary nat _ _
  refine ⟨local_tests w x pr rate ready fit room ad summary,?_⟩
  apply bound (k:=k) len x.dom x.m x.l x.agrees _ refineR nat
  intro a y word same
  apply reads a y
  exact Prod.ext (Collect.observed_letters word) same

end CutOverlaps.History.Junction.Panel
end

/-! Compatible quotients and fibres, from the raw finite family and
the one-sided absolute continuity of the stationary ergodic cut. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction
variable {A E : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : Law A} {S : Similarities A E}

theorem IntegrableWords.no_gap [Countable A] {N : ℕ} (d : IntegrableWords p S)
    (c : WordCode p S N) (spell : Ledger.FiniteSpelling c) : ¬ S.gap p := by
  rintro ⟨W,w,lt,strict,bad⟩
  obtain ⟨x,hx⟩ := (IntegrableWords.carrier_ae p S).exists
  have arc := d.arcTest w lt strict
  have tested := Panel.supply d c w arc hx (stdOrthonormalBasis ℝ E).repr
  have eq := Ledger.speed_eq d c spell w lt strict hx tested
  exact bad.ne eq.symm

variable [Fintype A]

theorem Similarities.compatible (S : Similarities A E) (p : Law A) (bd : S.bounded) :
    S.Conclusion p := by
  refine (S.reduction p bd).resolve_right ?_
  rintro ⟨s,hs,h⟩
  letI := Trip.exists_trip hs
  exact (S.returns hs bd).no_gap (S.rawTrips hs) (Ledger.finite_trips S hs) h

/-- Theorem 1.3.2. Endpoint entropy rates are obtained with their actual state
conditioning, and every compatible quotient and its fibres are included. -/
theorem SimInput.compatible (g : SimInput A E) (p : Law A) :
    g.system.Conclusion p :=
  g.system.compatible p g.bounded

end CutOverlaps.History.Junction
end
