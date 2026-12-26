import CutOverlaps.ConformalComparison

/-! Actual arrangements in spelling order realize each of the two laws at a height increase of at most four. -/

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

def body (z : Parts A b n m) : Word A (full b n m) :=
  Fin.append (Fin.append z.1.1 z.1.2) (Fin.append z.2.1 (Fin.append z.2.2.1 z.2.2.2))

abbrev Draw (A : Type*) (b n m : ℕ) := Outer A b n × Inner A b m

def plus (z : Draw A b n m) := forward z.1 z.2
def minus (z : Draw A b n m) := other z.1 z.2

variable {μ : Measure (Word A m)}

theorem Certified.body (h : Certified p k μ) (b n : ℕ) :
    Built p (k+3) (dress p b n μ) Pulse.body := by
  haveI := h.prob
  have B := (Certified.source (k := k) p b).built
  have W := (Certified.source (k := k) p n).built
  have L := B.concat W
  have R := (B.mono (Nat.le_succ _)).concat (B.concat h.built)
  exact (L.mono (Nat.le_succ _)).concat R

theorem Certified.plus (h : Certified p k μ) (b n : ℕ) :
    Built p (k+4) (trial p b n μ) Pulse.plus := by
  haveI := h.prob
  have left := h.built.mono (Nat.le_add_right k 3)
  exact (left.concat (h.body b n)).pull (permute p b n μ)

theorem Certified.minus (h : Certified p k μ) (b n : ℕ) :
    Built p (k+4) (trial p b n μ) Pulse.minus := by
  haveI := h.prob
  have last : MeasurePreserving Prod.snd (μ.prod (dress p b n μ)) (dress p b n μ) :=
    ⟨measurable_snd,Measure.snd_prod⟩
  exact ((h.body b n).mono (Nat.le_succ _)).pull (last.comp (permute p b n μ))

end Pulse

end CutOverlaps.Lorentz
end

/-! The conditioning label for the next step is determined by the disclosed data. The actual word may lose arbitrary information on the way to its derivative record. -/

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

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]

open scoped GroupGain
variable {p : Process A} {e : OrthonormalBasis ι ℝ E}
variable {μ : Measure (Word A m)} [IsProbabilityMeasure μ]

variable {k : ℕ} {ρ J L U w : ℝ}
open Step

def known (A : Type*) [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (b n m : ℕ) := divulge (Outer A b n) (visible A b m)

def respects (u : Draw A b n m → Word A l) :=
  ∀ z z', z' ∈ (known A b n m).atPoint z → u z' ∈ (caps A b l).atPoint (u z)

theorem larger (h : b ≤ m) : respects (plus (A := A) (b := b) (n := n) (m := m)) := by
  rintro ⟨d,t⟩ ⟨d',v⟩ hv
  have e : d' = d := hv.1
  subst d'
  change extra d.1.1 d.1.2 d.2 v ∈ (caps A b _).atPoint (extra d.1.1 d.1.2 d.2 t)
  rw [caps_equiv,first_extra _ _ _ _ h,first_extra _ _ _ _ h,last_extra _ _ _ _ h,
    last_extra _ _ _ _ h]
  exact ⟨(caps_equiv.mp (show v.1.1 ∈ (caps A b m).atPoint t.1.1 from hv.2.1)).1,
    (caps_equiv.mp (show v.2 ∈ (caps A b m).atPoint t.2 from hv.2.2)).2⟩

theorem smaller (h : b ≤ m) : respects (minus (A := A) (b := b) (n := n) (m := m)) := by
  rintro ⟨d,t⟩ ⟨d',v⟩ hv
  have e : d' = d := hv.1
  subst d'
  change plain d.1.1 d.1.2 d.2 v ∈ (caps A b _).atPoint (plain d.1.1 d.1.2 d.2 t)
  rw [caps_equiv,first_plain,first_plain,last_plain _ _ _ _ h,last_plain _ _ _ _ h]
  exact ⟨rfl,(caps_equiv.mp (show v.2 ∈ (caps A b m).atPoint t.2 from hv.2.2)).2⟩

omit [LinearOrder ι] in
theorem charged (e : OrthonormalBasis ι ℝ E) (f : A → Lift E) (x : E) (N : ℕ)
    (p : Process A) (μ : Measure (Word A m)) [IsProbabilityMeasure μ]
    {u : Draw A b n m → Word A l} (seen : respects u) :
    (∫ t, bill e f x N p μ (fun z => u (t,z)) ∂outskirts p b n) ≤
      grade e f x b N ((trial p b n μ).map u) := by
  let T := sight e f x N u
  have row : (∫ t, bill e f x N p μ (fun z => u (t,z)) ∂outskirts p b n) =
      cost (trial p b n μ) T (known A b n m) :=
    (average (outskirts p b n) (innerLaw p b μ) (visible A b m) T).symm
  rw [row,grade,cost,cost,←read_entropy (measurable_of_finite u)]
  exact entropy_mono _ MeasurableSet.univ T seen

end Pulse

end CutOverlaps.Lorentz
end

/-! Choose a single realized cut pattern. Quantitative growth is required only while the grade is below the desired threshold. -/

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

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]

open scoped GroupGain
variable {p : Process A} {e : OrthonormalBasis ι ℝ E}
variable {μ : Measure (Word A m)} [IsProbabilityMeasure μ]

variable {k : ℕ} {ρ J L U w : ℝ}
open Step

def Advance (p : Process A) (f : A → Lift E) (x : E) (e : OrthonormalBasis ι ℝ E)
    (ρ J L : ℝ) (b n N : ℕ) :=
  ∀ {k m : ℕ} {μ : Measure (Word A m)}, Certified p k μ → b ≤ m →
    ∃ (l : ℕ) (ν : Measure (Word A l)), Certified p (k+4) ν ∧ b ≤ l ∧ l ≤ 2*m+3*b+n ∧
      ρ*N ≤ grade e f x b N μ + J + L * (grade e f x b N ν - grade e f x b N μ)

omit [LinearOrder ι] in
theorem upgrade [Nonempty A]
    (all : ∀ m, Excess (Y := Word A m) q e p ρ J L U n b N) (pl : 0 ≤ L)
    (d : Sharp q b N) (hx : x ∈ q.I)
    (pw : 0 < w) (live : ∀ i, w ≤ (Angles.marginal p n).real {i}) :
    Advance p f x e ρ (offsetCost ι A n J L U w) (2*slopeCost A n L w) b n N := by
  intro k m μ h big
  haveI := h.prob
  let g := grade e f x b N μ
  let M := trial p b n μ
  let X := M.map plus
  let Y := M.map minus
  let a := grade e f x b N X
  let c := grade e f x b N Y
  have ps := slope_nn A n pl pw
  have bigger := charged e f x N p μ (u := plus) (n := n) (b := b) (larger big)
  have lesser := charged e f x N p μ (u := minus) (n := n) (b := b) (smaller big)
  change (∫ t, bill e f x N p μ (forward t) ∂outskirts p b n) ≤ a at bigger
  change (∫ t, bill e f x N p μ (other t) ∂outskirts p b n) ≤ c at lesser
  have up : ρ*N ≤ g + offsetCost ι A n J L U w + slopeCost A n L w * (a+c-2*g) := by
    apply ((all m).total pl d big hx μ pw live).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub (add_le_add bigger lesser) le_rfl) ps)
  have pick {z : ℝ} (hz : a+c ≤ 2*z) :
      ρ*N ≤ g + offsetCost ι A n J L U w + (2*slopeCost A n L w)*(z-g) := by
    apply up.trans
    rw [mul_comm (2:ℝ) (slopeCost A n L w),mul_assoc,mul_sub (2:ℝ)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub hz le_rfl) ps)
  rcases le_total a c with ha|hc
  · exact ⟨_,Y,h.minus b n,by unfold full; omega,by unfold full; omega,
      pick (z := c) (by rw [two_mul]; exact add_le_add ha le_rfl)⟩
  exact ⟨_,X,h.plus b n,by unfold full; omega,by unfold full; omega,
    pick (z := a) (by rw [two_mul]; exact add_le_add le_rfl hc)⟩

end Pulse

end CutOverlaps.Lorentz
end

/-! A bounded number of applications suffices, with an explicit linear length bound. Once the threshold is reached the spelling is retained. -/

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

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]

open scoped GroupGain
variable {p : Process A} {e : OrthonormalBasis ι ℝ E}
variable {μ : Measure (Word A m)} [IsProbabilityMeasure μ]

variable {k : ℕ} {ρ J L U w : ℝ}
open Step

variable {η : ℝ}

def steps (b n : ℕ) : ℕ → ℕ
  | 0 => b
  | r+1 => 2 * steps b n r + 3*b + n

theorem step_bound (b n r : ℕ) : steps b n r ≤ steps b n (r+1) := by
  rw [steps]
  omega

theorem step_length (C n N : ℕ) (p : 0 < N) (r : ℕ) :
    steps (C*(N+1)) n r ≤ steps (2*C) n r * N := by
  have initial : C*(N+1) ≤ (2*C)*N := by
    rw [mul_comm (2:ℕ),mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  induction r with
  | zero => exact initial
  | succ r ih =>
    rw [steps,steps,add_mul,add_mul,mul_assoc,mul_assoc 3]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 ih)
      (Nat.mul_le_mul_left 3 initial)) (Nat.le_mul_of_pos_right n p)

theorem step_gain {y z : ℝ} (pe : 0 < η) (pl : 0 ≤ L) (slack : J ≤ η*N)
    (up : ρ*N ≤ y + J + L*(z-y)) (short : y < (ρ-2*η)*N) :
    y + (η/(L+1))*N ≤ z := by
  have h : η*N < L*(z-y) := by linarith only [slack,short,up]
  have pos : 0 ≤ z-y := by
    by_contra! e
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos pl e.le))
      ((mul_nonneg pe.le (Nat.cast_nonneg _)).trans_lt h)
  rw [←le_sub_iff_add_le',div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < L+1)]
  linarith only [h,pos]

omit [LinearOrder ι] in
theorem Advance.iterate (s : Advance p f x e ρ J L b n N)
    (pe : 0 < η) (pl : 0 ≤ L) (slack : J ≤ η*N) (r : ℕ) :
    ∃ (m : ℕ) (μ : Measure (Word A m)), Certified p (4*r) μ ∧ b ≤ m ∧ m ≤ steps b n r ∧
      min ((ρ-2*η)*N) ((r:ℝ)*(η/(L+1))*N) ≤ grade e f x b N μ := by
  induction r with
  | zero =>
    refine ⟨b,Angles.marginal p b,.source _ _,le_rfl,le_rfl,?_⟩
    rw [Nat.cast_zero,zero_mul,zero_mul]
    exact (min_le_right _ _).trans (entropy_nonneg _ MeasurableSet.univ _ _)
  | succ r ih =>
    obtain ⟨m,μ,c,l,h,lev⟩ := ih
    by_cases ready : (ρ-2*η)*N ≤ grade e f x b N μ
    · exact ⟨_,μ,c.mono (by omega),l,h.trans (step_bound b n r),(min_le_left _ _).trans ready⟩
    obtain ⟨m',ν,c',l',h',cost⟩ := s c l
    refine ⟨_,ν,c'.mono (by omega),l',h'.trans ?_,(min_le_right _ _).trans ?_⟩
    · rw [steps]
      omega
    have prior := (min_le_iff.mp lev).resolve_left ready
    have gain := step_gain pe pl slack cost (lt_of_not_ge ready)
    rw [Nat.cast_succ,add_mul,one_mul,add_mul]
    exact (add_le_add prior le_rfl).trans gain

end Pulse

end CutOverlaps.Lorentz
end

/-! A single law of linearly many letters has almost full conditional derivative entropy at every input point. The cut height is independent of the required resolution. -/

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

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]

open scoped GroupGain
variable {p : Process A} {e : OrthonormalBasis ι ℝ E}
variable {μ : Measure (Word A m)} [IsProbabilityMeasure μ]

variable {k : ℕ} {ρ J L U w : ℝ}
open Step

variable [Nonempty A] [Nonempty ι] {η ε α β : ℝ}

theorem affordable (J : ℝ) (pe : 0 < η) :
    ∀ᶠ N : ℕ in atTop, J ≤ η*N := by
  obtain ⟨n,h⟩ := exists_nat_gt (J/η)
  filter_upwards [eventually_ge_atTop n] with N big
  rw [mul_comm]
  exact (div_le_iff₀ pe).mp (h.le.trans (Nat.cast_le.mpr big))

theorem fill (q : Core Ω f) (ho : o ∈ Ω)
    (span : hull (range (Core.point f o)) = ⊤)
    (moves : ¬ ∃ v : Option E, ∀ i, (f i).act v = v)
    (e : OrthonormalBasis ι ℝ E) (p : Process A) (hp : p.Positive)
    (pe : 0 < η) (ue : η < rank ι) :
    ∃ k C : ℕ, ∀ᶠ N : ℕ in atTop, ∃ (m b : ℕ) (μ : Measure (Word A m)),
      Certified p k μ ∧ m ≤ C*N ∧ b ≤ m ∧ Sharp q b N ∧
      ∀ y ∈ q.I, ((rank ι:ℝ)-5*η)*N ≤ grade e f y b N μ := by
  obtain ⟨n,J,L,U,D,pl,hi⟩ := uniform q ho span moves e p hp pe ue
  obtain ⟨w,pw,live⟩ := atom_low p hp n
  obtain ⟨C,hd,_,narrow⟩ := sharp q D
  let start := Core.point f o (Classical.arbitrary (Path A))
  have inside : start ∈ q.I := q.member ho _
  let J' := offsetCost ι A n J L U w
  let L' := (2:ℝ)*slopeCost A n L w
  have ps : 0 ≤ L' := mul_nonneg zero_le_two (slope_nn A n pl pw)
  have inc : 0 < η/(L'+1) := by positivity
  obtain ⟨r,g⟩ := exists_nat_gt ((((rank ι:ℝ)-2*η)-2*η)/(η/(L'+1)))
  have cr := ((div_lt_iff₀ inc).mp g).le
  refine ⟨4*r,steps (2*C) n r,?_⟩
  filter_upwards [hi,affordable J' pe,affordable (penalty ι) pe,
    eventually_gt_atTop 0] with N rich paid low pos
  have up : Advance p f start e ((rank ι:ℝ)-2*η) J' L' (C*(N+1)) n N := by
    intro k m μ h s
    exact upgrade (rich _ (Nat.mul_le_mul_right (N+1) hd)) pl (narrow N) inside pw live h s
  obtain ⟨m,μ,h,l,s,v⟩ := up.iterate pe ps paid r
  rw [min_eq_left (mul_le_mul_of_nonneg_right cr (Nat.cast_nonneg _))] at v
  haveI := h.prob
  refine ⟨m,C*(N+1),μ,h,s.trans (step_length C n N pos r),l,narrow N,?_⟩
  intro y hy
  linarith only [v,low,grade_move e μ (narrow N) l inside hy]

end Pulse

end CutOverlaps.Lorentz
end

/-! The derivative flag for the full-dimensional family. Only the original geometric assumptions and positivity of the stationary input process are used. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology
open Pulse Motion

variable {Ω : Set E} {f : A → Lift E} {o : E} [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

theorem Core.marker (q : Core Ω f) (ho : o ∈ Ω)
    (span : hull (range (Core.point f o)) = ⊤)
    (moves : ¬ ∃ v : Option E, ∀ i, (f i).act v = v)
    (e : OrthonormalBasis ι ℝ E) (p : Process A) (hp : p.Positive)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ k C : ℕ, ∀ᶠ N : ℕ in atTop, Nonempty (Marker q e p α β k C N) := by
  obtain ⟨ε,pe,ready⟩ := prepared (Pulse.rank ι) hα hβ
  have pos : 0 < (Pulse.rank ι:ℝ) := by
    exact_mod_cast (show 0 < Pulse.rank ι from Fintype.card_pos)
  let η := min (ε/5) ((Pulse.rank ι:ℝ)/2)
  have small : 0 < η := lt_min (by positivity) (half_pos pos)
  have lt : η < Pulse.rank ι := (min_le_right ..).trans_lt (half_lt_self pos)
  have margin : 5*η ≤ ε := by linarith only [show η ≤ ε/5 from min_le_left ..]
  obtain ⟨k,C,rich⟩ := fill q ho span moves e p hp small lt
  obtain ⟨M,pm,height⟩ := height_limit q C
  refine ⟨k,C,?_⟩
  filter_upwards [rich,ready (quota E ι 1) M pm,eventually_gt_atTop 0] with N lev top pn
  obtain ⟨m,b,μ,⟨ν,w,rfl⟩,len,long,d,score⟩ := lev
  let g := fun y : ↥q.I => field (m := m) f y.val
  have good (y : ↥q.I) :
      ((Pulse.rank ι:ℝ)-ε)*N ≤ grade e f y.val b N (ν.map (block 0 m)) :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left margin _) (Nat.cast_nonneg _)).trans
      (score y.val y.property)
  obtain ⟨guard,label,angles,threshold⟩ := Motion.screen e (ν.map (block 0 m)) (caps A b m) g top
    (fun y => height N pn len y.val y.property) good
  refine ⟨⟨m,len,ν,w,guard,angles,threshold,?_⟩⟩
  rw [label]
  exact fun _ _ same _ hx _ hy => (caps_close q long same hx hy).trans d.narrow

end CutOverlaps.Lorentz
end
