import CutOverlaps.BorderBlindWords

/-! Deterministic refinements of past and future observations. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*}  {s t : ℕ}

open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {d : A → E ≃ᵃ[ℝ] E} {α β : E} {a b : List A}

variable {I : Type*} {K : I → Word A n} {i j : ℕ}

theorem windows (x y : Path A) (n : ℕ) :
    block 0 n x = block 0 n y ↔ chunk n x = chunk n y := by
  rw [←Scheme.letters,←Scheme.letters,List.ofFn_injective.eq_iff]

theorem at_row (x y : Path A) (n i : ℕ) :
    row n i x = row n i y ↔ chunk n (shift ((i*n:ℕ):ℤ) x) =
      chunk n (shift ((i*n:ℕ):ℤ) y) := windows _ _ _

theorem outside (x y : Path A) (n : ℕ) :
    Bridge.exterior n x = Bridge.exterior n y ↔
      past x = past y ∧ future (shift n x) = future (shift n y) := by
  rw [Bridge.exterior,Bridge.exterior,←sew_of,←sew_of]
  constructor
  · intro h
    have z := congrArg (CommonStates.Process.cut 0) h
    rwa [cut_sew,cut_sew,Prod.mk.injEq] at z
  exact fun ⟨e,f⟩ => by rw [e,f]

theorem farther (e : future (shift n x) = future (shift n y)) (l : n ≤ m) :
    future (shift m x) = future (shift m y) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  funext i
  have h := congrFun e (r+i)
  simp only [future_at,shift,Nat.cast_add] at h ⊢
  convert h using 2 <;> ring

theorem following (e : future (shift n x) = future (shift n y)) (l : n ≤ i*m) :
    row m i x = row m i y := by
  apply (at_row _ _ _ _).mpr
  have g := farther e l
  apply congrArg List.ofFn
  funext j
  simpa only [future_at] using congrFun g j.val

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! The full exterior of a single block already supplies the labels and every earlier word. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Cost.Sharp

variable {A : Type*}  {s t : ℕ}

open Similarities Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {g : SimInput A E} {U V W : Submodule ℝ E} {u v w : List A}
variable {x y : Path A} {n m k : ℕ} {L : AffineSubspace ℝ E}

variable {d : A → E ≃ᵃ[ℝ] E} {α β : E} {a b : List A}

variable {I : Type*} {K : I → Word A n} {i j : ℕ}

theorem read (K : I → Word A n) (t i : ℕ) (x y : Path A) :
    reveal K t i x = reveal K t i y ↔
      Bridge.exterior (t*n) x = Bridge.exterior (t*n) y ∧
      (∀ j < t, label K (row n j x) = label K (row n j y)) ∧
      chunk (i*n) x = chunk (i*n) y := by
  simp only [reveal,Prod.mk.injEq,windows]
  simp only [funext_iff,Fin.forall_iff]

theorem step (K : I → Word A n) (t i : ℕ) (x y : Path A) :
    reveal K t (i+1) x = reveal K t (i+1) y ↔
      reveal K t i x = reveal K t i y ∧ row n i x = row n i y := by
  rw [read,read,Nat.succ_mul,chunk_add,chunk_add,at_row]
  refine ⟨fun ⟨e,f,a⟩ => ?_,fun ⟨⟨e,f,h⟩,r⟩ => ⟨e,f,by rw [h,r]⟩⟩
  have b := List.append_inj a (by simp)
  exact ⟨⟨e,f,b.1⟩,b.2⟩

theorem whole (l : i < t)
    (q : localView K (shift ((i*n:ℕ):ℤ) x) = localView K (shift ((i*n:ℕ):ℤ) y)) :
    reveal K t i x = reveal K t i y := by
  rw [localView,localView,Prod.mk.injEq,outside] at q
  have e : Clock.atCut (i*n) x = Clock.atCut (i*n) y := q.1.1
  have b := (Clock.equals _ _ _).mp e
  have f : future (shift ((i*n+n:ℕ):ℤ) x) = future (shift ((i*n+n:ℕ):ℤ) y) := by
    rw [Nat.cast_add,←add_at,←add_at]
    exact q.1.2
  refine (read _ _ _ _ _).mpr ⟨(outside _ _ _).mpr
    ⟨b.1,farther f (by rw [←Nat.succ_mul]; exact Nat.mul_le_mul_right n l)⟩,?_,b.2⟩
  intro j _
  rcases lt_trichotomy j i with lt|rfl|gt
  · exact congrArg (label K) ((at_row _ _ _ _).mpr
      (Clock.same (by rw [←Nat.succ_mul]; exact Nat.mul_le_mul_right n lt) e))
  · exact q.2
  exact congrArg (label K) (following f (by rw [←Nat.succ_mul]; exact Nat.mul_le_mul_right n gt))

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! Even after masking each member of the pack, the labels determine the sum-quotient map. -/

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

variable {i j : ℕ}

theorem merged_rows (q : Pack P K) (e : label K (row n i x) = label K (row n i y)) :
    blind g.f (join P) (chunk n (shift ((i*n:ℕ):ℤ) x))
      (chunk n (shift ((i*n:ℕ):ℤ) y)) := by
  rcases options e with same|⟨⟨a,ha⟩,⟨b,hb⟩⟩
  · rw [(at_row _ _ _ _).mp same]
    exact refl _ _ _
  have u := q.merged a b
  rwa [ha,hb,row,row,Scheme.letters,Scheme.letters] at u

theorem total_merge (h : Full p) (fin : p.active.Finite) (q : Pack P K)
    (e : ∀ j < t, label K (row n j x) = label K (row n j y)) :
    blind g.f (join P) (chunk (t*n) x) (chunk (t*n) y) := by
  induction t with
  | zero =>
    rw [Nat.zero_mul,show chunk 0 x = chunk 0 y by simp [chunk]]
    exact refl _ _ _
  | succ t ih =>
    rw [Nat.succ_mul,chunk_add,chunk_add]
    exact lift_blind (unchanged (join_stable h fin P) _)
      (ih fun j l => e j (Nat.lt_succ_of_lt l)) (merged_rows q (e t (Nat.lt_succ_self _)))

theorem coarse (h : Full p) (fin : p.active.Finite) (q : Pack P K)
    (b : Ambient p g.system) (e : reveal K t i x = reveal K t i y) :
    g.system.observable p (join P) (t*n) x = g.system.observable p (join P) (t*n) y :=
  (b.observed _ _ _ _).mpr (total_merge h fin q ((read _ _ _ _ _).mp e).2.1)

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! Condition on exterior and labels. Measure the remaining single-block entropy in bits. -/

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

variable {I : Type*} {K : I → Word A n} {i j : ℕ}

variable [Fintype A] [MeasurableSingletonClass A] [Nonempty A]

omit [Nonempty A] in
theorem flags (A : Type*) [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] (n : ℕ) :
    MeasurableSingletonClass (Word A n ⊕ Unit) :=
  ⟨fun _ => measurableSet_sum_iff.mpr
    ⟨(Set.to_countable _).measurableSet,(Set.to_countable _).measurableSet⟩⟩

omit [Nonempty A] in
theorem diagonal (A : Type*) [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] (n : ℕ) :
    MeasurableEq (Path A × (Word A n ⊕ Unit)) := by
  letI := flags A n
  letI := upgradeStandardBorel (Path A × (Word A n ⊕ Unit))
  infer_instance

def single (p : Law A) (K : I → Word A n) : Conditional p.μ (localView K) := by
  letI := diagonal A n
  exact Conditional.given p.μ (local_m K)

def masked (p : Law A) (K : I → Word A n) (t i : ℕ) : Conditional p.μ (reveal K t i) := by
  letI := flags A n
  letI := upgradeStandardBorel (Path A × (Fin t → Word A n ⊕ Unit) × Word A (i*n))
  exact Conditional.given p.μ (reveal_m K t i)

def rawAt (A : Type*) [MeasurableSpace A] [MeasurableSingletonClass A] (n i : ℕ) :=
  (Scheme.raw A n).pull (measurable_shift ((i*n:ℕ):ℤ))

def price (p : Law A) (K : I → Word A n) := (single p K).entropy (Scheme.raw A n)

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! The entropy of each as yet unread word is bounded below by the same single-block price. -/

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

variable {I : Type*} {K : I → Word A n} {i j : ℕ}

variable [Fintype A] [MeasurableSingletonClass A] [Nonempty A]

theorem minimum (p : Law A) (K : I → Word A n) (l : i < t) :
    price p K ≤ (masked p K t i).entropy (rawAt A n i) := by
  letI := diagonal A n
  have eq := shifted (single p K) (local_m K)
    (p.moves (i*n)) (p.moves_back (i*n)) (ahead (i*n)) (Scheme.raw A n)
  rw [price,←eq]
  refine Conditional.refine _ _ (rawAt A n i) (Report.uniform _ _).1 ?_
  let L := (single p K).advance (local_m K) (p.moves (i*n)) (p.moves_back (i*n)) (ahead (i*n))
  filter_upwards [L.fibre] with x h
  exact h.mono fun _ e => whole l e

theorem nonneg (p : Law A) (K : I → Word A n) : 0 ≤ price p K :=
  integral_nonneg ((single p K).surprise_nn _)

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! What is available from one map representative. The sum map is always known, and a common exterior also fixes the projected initial point. -/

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

def legal (p : Law A) (n : ℕ) (x : Path A) :=
  p.state x ∈ p.active ∧ p.state (shift n x) ∈ p.active

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem legal_ae (p : Law A) (n : ℕ) : ∀ᵐ x ∂p.μ, legal p n x :=
  p.active_ae.and ((p.moves n).quasiMeasurePreserving.ae p.active_ae)

variable {T : Family p S.Y S.f}
omit [Nonempty A]

theorem represented (b : Ambient p S) (T : Family p S.Y S.f) (e : legal p n x) :
    blind S.f (T.val (p.state x)) (chunk n x)
      (List.ofFn ((S.scheme T).representative n x)) := by
  intro z
  exact (S.scheme T).same_iff.mp ((S.scheme T).represents n x) z (by
    change z ∈ p.room S.Y (p.state (shift n x))
    rw [b.each _ e.2]
    exact AffineSubspace.mem_top _ _ _)

theorem forget (b : Ambient p S) (ex : legal p n x) (ey : legal p n y)
    (v : (S.scheme T).representative n x = (S.scheme T).representative n y) :
    S.observable p (join T) n x = S.observable p (join T) n y := by
  apply (b.observed _ _ _ _).mpr
  intro z
  have hx := represented b T ex z
  have hy := represented b T ey z
  rw [v] at hx
  have incl {w : Path A} (e : legal p n w) : T.val (p.state w) ≤ join T :=
    le_sSup ⟨_,e.1,rfl⟩
  simpa only [sub_sub_sub_cancel_right] using (join T).sub_mem (incl ex hx) (incl ey hy)

theorem initial (b : Ambient p S) (ex : legal p n x) (ey : legal p n y)
    (u : Bridge.exterior n x = Bridge.exterior n y)
    (v : (S.scheme T).representative n x = (S.scheme T).representative n y) :
    S.Y x - S.Y y ∈ T.val (p.state x) := by
  have h := (outside _ _ _).mp u
  have start : p.state x = p.state y := congrArg p.left h.1
  have stop := S.causal _ _ h.2
  have hx := represented b T ex (S.Y (shift n y))
  have hy := represented b T ey (S.Y (shift n y))
  rw [v] at hx
  rw [←start] at hy
  rw [S.code.iterate x n,S.code.iterate y n,stop]
  simpa only [sub_sub_sub_cancel_right] using (T.val (p.state x)).sub_mem hx hy

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! Transport the projected point across the known prefix. Separation then distinguishes the hidden word without any conditioning on its final state. -/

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

variable {i j : ℕ}

omit [Nonempty A] [MeasurableSingletonClass A] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem transport {T : Family p S.Y S.f}
    (u : p.route (p.cell (p.state x)) (p.cell (p.state (shift n x))) (chunk n x))
    (e : chunk n x = chunk n y)
    (h : S.Y x - S.Y y ∈ T.val (p.state x)) :
    S.Y (shift n x) - S.Y (shift n y) ∈ T.val (p.state (shift n x)) := by
  rw [S.code.iterate x n,S.code.iterate y n,←e] at h
  exact (pull (T.property.along.product u) _ _).mp h

theorem isolate (q : Pack P K) (hs : s ∈ p.active)
    (e : label K (block 0 n x) = label K (block 0 n y))
    (h : g.system.Y x - g.system.Y y ∈ P.val s) :
    block 0 n x = block 0 n y := by
  rcases options e with same|⟨⟨a,ha⟩,⟨b,hb⟩⟩
  · exact same
  by_contra diff
  have ne : a ≠ b := by
    intro eq
    exact diff (ha.symm.trans ((congrArg K eq).trans hb))
  have r := q.clear a b ne s hs (shift n x) (shift n y)
  rw [ha,hb,Scheme.letters,Scheme.letters] at r
  rw [g.system.code.iterate x n,g.system.code.iterate y n] at h
  exact r h

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! One step of the entropy telescoping argument. Knowing the actual representative lets us reveal the next word at the expense of its conditional entropy. -/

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

variable {i j : ℕ}

theorem deduct (b : Ambient p g.system) (q : Pack P K) (l : i < t) :
    price p K + (masked p K t (i+1)).entropy ((g.system.scheme P).representative (t*n)) ≤
      (masked p K t i).entropy ((g.system.scheme P).representative (t*n)) := by
  let R := (g.system.scheme P).representative (t*n)
  let T := rawAt A n i
  have good := (legal_ae p (t*n)).and ((p.segment (i*n)).and
    ((p.moves (i*n)).quasiMeasurePreserving.ae p.active_ae))
  refine (add_le_add_left (minimum p K l) _).trans ?_
  refine subtract (masked p K t i) (masked p K t (i+1)) R T (Report.uniform _ _).1
    (Report.uniform _ _).1 (step K t i) good ?_
  intro x y hx hy e r
  obtain ⟨u,d,f⟩ := (read _ _ _ _ _).mp e
  exact isolate q hy.2.2 (d i l) (transport hy.2.1 f (initial b hy.1 hx.1 u r))

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! Summing over the original deterministic block positions does not require an independent sequence of blocks. -/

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

variable {i j : ℕ}

theorem telescope (b : Ambient p g.system) (q : Pack P K) (t : ℕ) :
    t * price p K ≤ (masked p K t 0).entropy ((g.system.scheme P).representative (t*n)) := by
  let R := (g.system.scheme P).representative (t*n)
  let H := fun i => (masked p K t i).entropy R
  have claim (i : ℕ) (l : i ≤ t) : i * price p K + H i ≤ H 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_assoc]
      exact (add_le_add le_rfl (deduct b q l)).trans (ih (Nat.le_of_succ_le l))
  have nn : 0 ≤ H t := integral_nonneg ((masked p K t t).surprise_nn R)
  exact (le_add_of_nonneg_right nn).trans (claim t le_rfl)

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! Information used in a coarser map cannot be used a second time for identifying the hidden blocks. -/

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

variable {Ω X Y I J : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → X} {G : Ω → Y}
    [Countable I] [Countable J]
open Report

variable [Nonempty Ω] [StandardBorelSpace Ω]

theorem conserve (K : Conditional μ F) (R : Report Ω I) (T : Report Ω J)
    (c : FiniteCost μ R) (d : FiniteCost μ T)
    (f : ∀ x y, F y = F x → T y = T x)
    {P : Ω → Prop} (good : ∀ᵐ x ∂μ, P x)
    (e : ∀ x y, P x → P y → R y = R x → T y = T x) :
    H μ T + K.entropy R ≤ H μ R := by
  letI : MeasurableSpace J := ⊤
  letI : MeasurableSingletonClass J := ⟨fun _ => trivial⟩
  let L := Conditional.given μ (T.measurable id)
  have h : K.entropy R ≤ L.entropy R := by
    refine K.refine L R c ?_
    exact K.fibre.mono fun x hx => hx.mono (fun y => f x y)
  have a := subtract (Conditional.plain μ) L R T c d
    (fun _ _ => by simp) good (fun x y hx hy _ => e x y hx hy)
  exact (add_le_add le_rfl h).trans a

end CutOverlaps.History.Junction.Cost.Sharp
end

/-! An extensive entropy gap, with no independence assumption and no penalty varying with the number of blocks. -/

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

variable {i j : ℕ}

theorem extensive (h : Full p) (fin : p.active.Finite) (b : Ambient p g.system)
    (q : Pack P K) (t : ℕ) :
    Report.H p.μ (g.system.observable p (join P) (t*n)) + t * price p K ≤
      (g.system.scheme P).free p.μ (t*n) := by
  let R := (g.system.scheme P).representative (t*n)
  let T := g.system.observable p (join P) (t*n)
  refine (add_le_add le_rfl (telescope b q t)).trans ?_
  exact conserve (masked p K t 0) R T (Report.uniform _ _).1 (paid ..)
    (fun _ _ => coarse h fin q b) (legal_ae p (t*n)) (fun x y hx hy => forget b hy hx)

theorem difference (h : Full p) (fin : p.active.Finite) (b : Ambient p g.system)
    (q : Pack P K) (hn : 0 < n) :
    g.system.speed p (join P) + price p K * Real.log 2 / n ≤ g.system.rate P := by
  have u : Tendsto (fun t : ℕ => t*n) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.le_mul_of_pos_right t hn) tendsto_id
  have v := ((speed_limit b (join_stable h fin P)).comp u).add_const (price p K * Real.log 2 / n)
  refine le_of_tendsto_of_tendsto v ((free_limit (S:=g.system) P).comp u) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  have r := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (extensive h fin b q t) log_two_pos.le)
    (Nat.cast_nonneg (α:=ℝ) (t*n))
  have z : (t:ℝ) ≠ 0 := (Nat.cast_pos.mpr ht).ne'
  rw [add_mul,add_div,mul_assoc (t:ℝ),Nat.cast_mul,mul_div_mul_left _ _ z,←Nat.cast_mul] at r
  exact r

end CutOverlaps.History.Junction.Cost.Sharp
end
