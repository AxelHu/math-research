import CutOverlaps.JunctionExchange

/-! Scale conversion for the translation and angular error in an
annulus. All quantities here are in natural logarithmic units. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

open Views
variable {o : E} {r s : List A} {c₁ C₁ : ℝ} {T : ℝ}

omit [BorelSpace E] [FiniteDimensional ℝ E] [Countable A] [MeasurableSingletonClass A]
    [Nonempty A] in
theorem scale_range (pc : 0 < c) (pR : 1 ≤ R)
    (p1 : 0 < c₁) (p2 : 0 < C₁)
    (sz : D ∈ Icc (c₁ * Real.exp (-a)) (C₁ * Real.exp (-a)))
    (eligible : spanCost S r ∈ Icc (a-t) (a-t+b))
    (bound : Trip.factor S.ρ r * ‖z‖ ∈ Icc (c * D) ((1+R) * D)) :
    ‖z‖ ∈ Icc (c * c₁ * Real.exp (-t)) ((1+R) * C₁ * Real.exp b * Real.exp (-t)) := by
  have nn : 0 ≤ 1+R := by linarith only [pR]
  constructor
  · apply (mul_le_mul_iff_right₀ (Trip.factor_pos S.pos r)).mp
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left sz.1 pc.le).trans bound.1)
    rw [←exp_cost,mul_comm (Real.exp _),mul_assoc (c * c₁),←Real.exp_add,←mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_pos pc p1).le
    exact Real.exp_le_exp.mpr (by linarith only [eligible.1])
  apply (mul_le_mul_iff_right₀ (Trip.factor_pos S.pos r)).mp
  refine bound.2.trans ((mul_le_mul_of_nonneg_left sz.2 nn).trans ?_)
  rw [←exp_cost,mul_comm (Real.exp _),mul_assoc (_ * C₁ * Real.exp b),
    ←Real.exp_add,mul_assoc ((1+R)*C₁),←Real.exp_add,←mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg nn p2.le)
  exact Real.exp_le_exp.mpr (by linarith only [eligible.2])

omit [BorelSpace E] [FiniteDimensional ℝ E] [Countable A] [MeasurableSingletonClass A]
    [Nonempty A] in
theorem scale_loss (pR : 1 ≤ R) (p2 : 0 < C₁)
    (sz : D ≤ C₁ * Real.exp (-a))
    (eligible : a-t ≤ spanCost S r)
    (low : R * Real.exp (-T) ≤ c) (rot : C₁ * R * Real.exp (-T) ≤ α)
    (far : T ≤ a-t) :
    R * Trip.factor S.ρ r ≤ c ∧ D * R ≤ α * Real.exp (-t) := by
  have nn : 0 ≤ R := zero_le_one.trans pR
  constructor
  · rw [←exp_cost]
    exact (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (far.trans eligible))) nn).trans low
  refine (mul_le_mul_of_nonneg_right sz nn).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right rot (Real.exp_pos _).le))
  rw [mul_right_comm C₁, mul_assoc (C₁*R),←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [far]))
    (mul_nonneg p2.le nn)

end Flight

end CutOverlaps.History.Junction
end

/-! An annular pair encountered at a good probe creates the forbidden
motion for every common outer prefix with the prescribed length. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

open Views
variable {o : E} {r s : List A} {c₁ C₁ : ℝ} {T : ℝ}

omit [Nonempty A] in
theorem moved_words (d : IntegrableWords p S) (w : S.stable p W) (po : o ∈ S.carrier p)
    (tr : Trap S o R) (pc : 0 < c) (p1 : 0 < c₁) (p2 : 0 < C₁)
    (low : R * Real.exp (-T) ≤ c) (rot : C₁ * R * Real.exp (-T) ≤ α)
    (far : T ≤ a-t) (eq : Trip.factor S.ρ v₁ = Trip.factor S.ρ v₂)
    (sz : distance S p W o v₁ v₂ ∈ Icc (c₁ * Real.exp (-a)) (C₁ * Real.exp (-a)))
    (eligible : front S k x ∈ Icc (a-t) (a-t+b))
    (hit : 2*c*distance S p W o v₁ v₂ ≤ ‖diff S W v₁ v₂ (S.Y x)‖)
    (len : spanCost S (s ++ (v₁ ++ chunk k x)) ∈ Icc u (u+B)) :
    ∃ z, Moved S p W u B t (c * c₁) ((1+R) * C₁ * Real.exp b) α
      (s ++ (v₁ ++ chunk k x)) (s ++ (v₂ ++ chunk k x)) z := by
  let r := chunk k x
  obtain ⟨y,hy,e⟩ := carrier_preimage d (v₁++r) (d.maps_carrier (v₂++r) po)
  obtain ⟨small,ang⟩ := scale_loss (S := S) (r := r) tr.pos p2 sz.2 eligible.1 low rot far
  have p := probe_hit d po tr (k := k) (x := x) small hit
  rw [pull_size w e eq] at p
  have bounds := scale_range pc tr.pos p1 p2 sz eligible p
  have nz := (mul_pos (mul_pos pc p1) (Real.exp_pos _)).trans_le bounds.1
  exact ⟨_,len,pull_axis w po hy nz,bounds,pair_error w (swap_error d po tr e eq ang) s⟩

end Flight

end CutOverlaps.History.Junction
end

/-! Insert a target immediately before time zero, keeping all exterior
coordinates fixed. The input of the insertion is precisely Bridge.exterior. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

open Views
variable {o : E} {r s : List A} {c₁ C₁ : ℝ} {T : ℝ}

variable {L N : ℕ} {w₁ w₂ : Word A n} {τ ζ : ℝ}
variable {G H U : Set (Path A)} {F : Set (Word A n)}

def plant (v : Word A n) (x : Path A) : Path A := fun i =>
  if hi : i < 0 then
    if h : -(n:ℤ) ≤ i then v ⟨(i+n).toNat,by omega⟩ else x (i+n)
  else x i

omit [MeasurableSingletonClass A] [Nonempty A] [Countable A] in
theorem plant_m (v : Word A n) : Measurable (plant v) := by
  apply measurable_pi_lambda
  intro i
  unfold plant
  split
  · split
    · exact measurable_const
    exact measurable_pi_apply _
  exact measurable_pi_apply _

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [MeasurableSpace A] in
theorem replant (n : ℕ) (x : Path A) :
    plant (block 0 n x) (Bridge.exterior n x) = shift n x := by
  funext i
  simp only [plant,block,Bridge.exterior,splice,shift]
  split
  · split
    · congr 1
      omega
    rw [if_pos (by omega : i + n < 0)]
  rfl

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [MeasurableSpace A] in
theorem plant_future (v : Word A n) (x : Path A) {i : ℤ} (h : 0 ≤ i) :
    plant v x i = x i := by simp only [plant,dif_neg (not_lt.mpr h)]

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [MeasurableSpace A] in
theorem plant_chunk (v : Word A n) (x : Path A) (k : ℕ) :
    chunk k (plant v x) = chunk k x := by
  apply congrArg List.ofFn
  funext i
  exact plant_future _ _ (Int.natCast_nonneg _)

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [MeasurableSpace A] in
theorem plant_target (v : Word A n) (x : Path A) :
    pastWord n (plant v x) = List.ofFn v := by
  apply congrArg List.ofFn
  funext i
  simp only [shift,plant,dif_pos (by omega : (i:ℤ) + -(n:ℤ) < 0),
    dif_pos (by omega : -(n:ℤ) ≤ (i:ℤ) + -(n:ℤ))]
  exact congrArg v (Fin.ext (by simp))

end Flight

end CutOverlaps.History.Junction
end

/-! At a common endpoint the suffixes coincide, the targets may
differ and all letters preceding the targets coincide. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

open Views
variable {o : E} {r s : List A} {c₁ C₁ : ℝ} {T : ℝ}

variable {L N : ℕ} {w₁ w₂ : Word A n} {τ ζ : ℝ}
variable {G H U : Set (Path A)} {F : Set (Word A n)}

def endpoint (k : ℕ) (v : Word A n) (x : Path A) := shift k (plant v x)

omit [MeasurableSingletonClass A] [Nonempty A] [Countable A] in
theorem endpoint_m (k : ℕ) (v : Word A n) : Measurable (endpoint k v) :=
  (measurable_shift _).comp (plant_m _)

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [MeasurableSpace A] in
theorem outer_word (m : ℕ) (v : Word A n) (x : Path A) :
    pastWord m (shift (-(n:ℤ)) (plant v x)) = pastWord m x := by
  apply congrArg List.ofFn
  funext i
  simp only [shift,plant,
    dif_pos (by omega : (i:ℤ) + -(m:ℤ) + -(n:ℤ) < 0),
    dif_neg (by omega : ¬ -(n:ℤ) ≤ (i:ℤ) + -(m:ℤ) + -(n:ℤ))]
  congr 1
  omega

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [MeasurableSpace A] in
theorem split_past (m n : ℕ) (x : Path A) :
    pastWord (m+n) x = pastWord m (shift (-(n:ℤ)) x) ++ pastWord n x := by
  rw [pastWord,chunk_add,pastWord,pastWord,add_at,add_at,
    show -(↑(m+n):ℤ) + m = -n by omega,show -(↑(m+n):ℤ) = -n + -m by omega]

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [MeasurableSpace A] in
theorem long_past (m k : ℕ) (v : Word A n) (x : Path A) :
    pastWord (m+n+k) (endpoint k v x) =
      pastWord m x ++ (List.ofFn v ++ chunk k x) := by
  rw [split_past,split_past,endpoint,back,outer_word,plant_target,List.append_assoc]
  simp only [pastWord,back,plant_chunk]

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [MeasurableSpace A] in
theorem equal_near (v w : Word A n) (x : Path A) (l : L ≤ k) :
    Bridge.collar L (endpoint k v x) = Bridge.collar L (endpoint k w x) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp only [Bridge.collar,block,endpoint,shift]
    rw [plant_future _ _ (by omega),plant_future _ _ (by omega)]
  simp only [Bridge.collar,block,endpoint,shift]
  rw [plant_future _ _ (by omega),plant_future _ _ (by omega)]

end Flight

end CutOverlaps.History.Junction
end

/-! Reading lengths from an endpoint after insertion. Equal-ratio
targets leave the entire cost unchanged beyond the target. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

open Views
variable {o : E} {r s : List A} {c₁ C₁ : ℝ} {T : ℝ}

variable {L N : ℕ} {w₁ w₂ : Word A n} {τ ζ : ℝ}
variable {G H U : Set (Path A)} {F : Set (Word A n)}

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E] in
theorem past_cost (S : Similarities A E) (n : ℕ) (x : Path A) :
    rear S n x = spanCost S (pastWord n x) := rfl

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E] in
theorem end_cost (S : Similarities A E) (v : Word A n) (x : Path A) (k : ℕ) :
    rear S k (endpoint k v x) = front S k x := by
  rw [rear,endpoint,back,front,plant_chunk,front]

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E] in
theorem whole_cost (S : Similarities A E) (v : Word A n) (x : Path A) (k : ℕ) :
    rear S (n+k) (endpoint k v x) = spanCost S (List.ofFn v) + front S k x := by
  rw [past_cost,split_past,endpoint,back,plant_target,pastWord,back,plant_chunk,span_add]
  rfl

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E] in
theorem same_cost
    (eq : Trip.factor S.ρ (List.ofFn w₁) = Trip.factor S.ρ (List.ofFn w₂)) (m k : ℕ) (x : Path A) :
    rear S (m+n+k) (endpoint k w₁ x) = rear S (m+n+k) (endpoint k w₂ x) := by
  simp only [past_cost,long_past,span_add]
  simp only [spanCost,eq]

end Flight

end CutOverlaps.History.Junction
end

/-! A missing suffix or prefix is paid through the first overshoot.
All possible lengths in a window remain available on the good set. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

open Views
variable {o : E} {r s : List A} {c₁ C₁ : ℝ} {T : ℝ}

variable {L N : ℕ} {w₁ w₂ : Word A n} {τ ζ : ℝ}
variable {G H U : Set (Path A)} {F : Set (Word A n)}

def miss (g : ℕ → Path A → ℝ) (u B : ℝ) :=
  {x | ¬ ∃ n, g n x ∈ Icc u (u+B)}

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem miss_m (r : Ladder g a) (u B : ℝ) : MeasurableSet (miss g u B) := by
  change MeasurableSet {x | ∃ n, g n x ∈ Icc u (u+B)}ᶜ
  rw [setOf_exists]
  exact (MeasurableSet.iUnion (fun n => r.meas _ measurableSet_Icc)).compl

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem enough {e : ℕ → ℤ} {w : Path A → ℝ}
    (r : Facing p a g h e w) (pe : 0 < ε) :
    ∀ᶠ B in atTop, ∀ u : ℝ, 0 ≤ u → p.μ.real (miss g u B) ≤ ε := by
  filter_upwards [r.tight pe] with B b u pu
  refine (measureReal_mono ?_).trans (b u pu)
  exact fun x hx => lt_of_not_ge fun hb => hx ⟨_,r.here.reaches u x,hb⟩

def penalty (S : Similarities A E) (L : ℕ) (T u B : ℝ) (G : Set (Path A)) :=
  G ∪ {x | T ≤ rear S L x} ∪ miss (rear S) u B

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E] in
theorem penalty_m (r : Ladder (rear S) a) (L : ℕ) (T u B : ℝ) (m : MeasurableSet G) :
    MeasurableSet (penalty S L T u B G) :=
  (m.union (measurableSet_le measurable_const (r.meas _))).union (miss_m r _ _)

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E] in
theorem length_after (r : Ladder (rear S) a)
    (el : front S k x ∈ Icc (level j-t) (level j-t+b))
    (far : T ≤ level j-t) (good : endpoint k w₁ x ∉ penalty S L T u B G) :
    L ≤ k := by
  by_contra! l
  apply good
  left
  right
  exact (far.trans el.1).trans ((end_cost S w₁ x k).ge.trans ((r.order _).monotone l.le))

end Flight

end CutOverlaps.History.Junction
end

/-! For every good comparison suffix, either the original terminal or
the terminal after exchanging the target belongs to the single exceptional event. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

open Views
variable {o : E} {r s : List A} {c₁ C₁ : ℝ} {T : ℝ}

variable {L N : ℕ} {w₁ w₂ : Word A n} {τ ζ : ℝ}
variable {G H U : Set (Path A)} {F : Set (Word A n)}

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E] in
theorem earlier (r : Ladder (rear S) a)
    (el : front S k x ∈ Icc (level j-t) (level j-t+b))
    (early : spanCost S (List.ofFn w₁) + (level j-t+b) ≤ u)
    (good : endpoint k w₁ x ∉ penalty S L T u B G) :
    ∃ m, rear S (m+n+k) (endpoint k w₁ x) ∈ Icc u (u+B) := by
  have b : rear S (n+k) (endpoint k w₁ x) ≤ u := by
    rw [whole_cost]
    exact (add_le_add_right el.2 _).trans early
  obtain ⟨i,h⟩ : ∃ i, rear S i (endpoint k w₁ x) ∈ Icc u (u+B) :=
    not_not.mp (fun e => good (Or.inr e))
  have e : n+k ≤ i := (r.order _).le_iff_le.mp (b.trans h.1)
  exact ⟨i-(n+k),by rwa [show i-(n+k)+n+k = i by omega]⟩

omit [Nonempty A] in
theorem bad_partner (d : IntegrableWords p S) (w : S.stable p W) (po : o ∈ S.carrier p)
    (tr : Trap S o R) (pc : 0 < c) (p1 : 0 < c₁) (p2 : 0 < C₁)
    (low : R * Real.exp (-T) ≤ c) (rot : C₁ * R * Real.exp (-T) ≤ α)
    (r : Ladder (rear S) a)
    (no : NoSwap p S W u B t (c * c₁) ((1+R) * C₁ * Real.exp b) α L G)
    (far : T ≤ level j-t)
    (early : spanCost S (List.ofFn w₁) + (level j-t+b) ≤ u)
    (pair : band S p W o c₁ C₁ j w₁ w₂)
    (el : front S k x ∈ Icc (level j-t) (level j-t+b))
    (probe : 2*c*distance S p W o (List.ofFn w₁) (List.ofFn w₂) ≤
      ‖diff S W (List.ofFn w₁) (List.ofFn w₂) (S.Y x)‖) :
    endpoint k w₁ x ∈ penalty S L T u B G ∨ endpoint k w₂ x ∈ penalty S L T u B G := by
  by_cases g : endpoint k w₁ x ∈ penalty S L T u B G
  · exact Or.inl g
  obtain ⟨m,hm⟩ := earlier r el early g
  have hy := hm
  rw [same_cost pair.1] at hy
  rw [past_cost,long_past] at hm
  obtain ⟨z,e⟩ := moved_words d w po tr pc p1 p2 low rot far pair.1 pair.2 el probe hm
  have eq := equal_near w₁ w₂ x (length_after r el far g)
  have h := no _ _ eq _ hy z (by rw [long_past,long_past]; exact e)
  exact h.imp (fun a => Or.inl (Or.inl a)) (fun a => Or.inl (Or.inl a))

end Flight

end CutOverlaps.History.Junction
end

/-! Measure comparisons for exterior events. The independent exterior
has exactly the original right half, even in the countable alphabet case. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

open Views
variable {o : E} {r s : List A} {c₁ C₁ : ℝ} {T : ℝ}

variable {L N : ℕ} {w₁ w₂ : Word A n} {τ ζ : ℝ}
variable {G H U : Set (Path A)} {F : Set (Word A n)}

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem joint_bound (p : Law A) (m : MeasurableSet G)
    (incl : ∀ x y, splice 0 (x,y) ∈ G → y ∈ H) :
    (joint p.μ 0).real G ≤ p.μ.real H := by
  have l : splice 0 ⁻¹' G ⊆ (univ : Set (Path A)) ×ˢ H :=
    fun z h => ⟨mem_univ _,incl z.1 z.2 h⟩
  rw [measureReal_def,joint,Measure.map_apply (measurable_splice _) m,measureReal_def]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  simpa only [Measure.prod_prod,measure_univ,one_mul] using measure_mono (μ := p.μ.prod p.μ) l

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E] in
theorem front_glue (S : Similarities A E) (n : ℕ) (x y : Path A) :
    front S n (splice 0 (x,y)) = front S n y := by
  unfold front
  rw [←Scheme.letters,←Scheme.letters n y,(Bridge.first_glue x y).1]

omit [BorelSpace E] [FiniteDimensional ℝ E] [Countable A] [MeasurableSingletonClass A]
    [Nonempty A] in
theorem joint_miss (r : Ladder (front S) a) (p : Law A) (t b : ℝ) :
    (joint p.μ 0).real (miss (front S) t b) ≤ p.μ.real (miss (front S) t b) := by
  apply joint_bound p (miss_m r _ _)
  intro x y e
  rintro ⟨k,hk⟩
  exact e ⟨k,by rwa [front_glue]⟩

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem outside_mono (p : Law A) (v : Word A n) (h : G ⊆ H) :
    Bridge.outside p v G ≤ Bridge.outside p v H :=
  div_le_div_of_nonneg_right
    (measureReal_mono (inter_subset_inter_right _ (preimage_mono h)))
    (Bridge.mass_nn p _)

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem outside_sub (p : Law A) (v : Word A n) (G H : Set (Path A)) :
    Bridge.outside p v (G ∪ H) ≤ Bridge.outside p v G + Bridge.outside p v H := by
  unfold Bridge.outside
  rw [preimage_union,inter_union_distrib_left,←add_div]
  exact div_le_div_of_nonneg_right (measureReal_union_le _ _) (Bridge.mass_nn p _)

end Flight

end CutOverlaps.History.Junction
end

/-! The event seen on inserting a given word into the exterior. A
vertex is selected if the conditional probability of the event is substantial. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

open Views
variable {o : E} {r s : List A} {c₁ C₁ : ℝ} {T : ℝ}

variable {L N : ℕ} {w₁ w₂ : Word A n} {τ ζ : ℝ}
variable {G H U : Set (Path A)} {F : Set (Word A n)}

def witness (S : Similarities A E) (t b : ℝ) (v : Word A n) (G : Set (Path A)) :=
  {x | ∃ k, front S k x ∈ Icc t (t+b) ∧ endpoint k v x ∈ G}

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nonempty A] in
theorem witness_m (S : Similarities A E) (t b : ℝ) (v : Word A n) (mg : MeasurableSet G) :
    MeasurableSet (witness S t b v G) := by
  unfold witness
  rw [setOf_exists]
  exact MeasurableSet.iUnion (fun k =>
    ((front_m S k) measurableSet_Icc).inter (endpoint_m k v mg))

def vertices (p : Law A) (S : Similarities A E) (F : Set (Word A n))
    (t b τ : ℝ) (G : Set (Path A)) (j : ℕ) :=
  {v | v ∈ F ∧ 4*τ ≤ Bridge.outside p v (witness S (level j-t) b v G)}

def Painted (p : Law A) (S : Similarities A E) (o : E)
    (F : Set (Word A n)) (color : Word A n → Fin L)
    (c C τ : ℝ) : Prop :=
  ∀ v ∈ F, (∀ (b : E) (Q : E →L[ℝ] E),
      (∀ x ∈ (S.carrier p).directionᗮ, Q x = 0) →
      12*τ ≤ Bridge.outside p v {x | 2*c*max ‖b‖ ‖Q‖ ≤ ‖b + Q (S.Y x-o)‖}) ∧
    ∀ H, MeasurableSet H → Bridge.outside p v H ≤ C * (joint p.μ 0).real H + τ ∧
      ∀ w ∈ F, color w = color v → Bridge.outside p v H ≤ Bridge.outside p w H + τ

omit [Nonempty A] in
theorem Painted.probed (d : IntegrableWords p S) (po : o ∈ S.carrier p)
    {color : Word A n → Fin L} (q : Painted p S o F color c C τ)
    (hv : w₁ ∈ F) (w₂ : Word A n) (W : Submodule ℝ E) :
    12*τ ≤ Bridge.outside p w₁ {x | 2*c*distance S p W o (List.ofFn w₁) (List.ofFn w₂) ≤
      ‖diff S W (List.ofFn w₁) (List.ofFn w₂) (S.Y x)‖} := by
  have h := (q _ hv).1 (diff S W (List.ofFn w₁) (List.ofFn w₂) o)
    (slope S p W (List.ofFn w₁) (List.ofFn w₂)) (off S p W _ _)
  convert h using 2
  ext x
  simp only [mem_setOf_eq]
  rw [affine_diff (all_carrier d po x) po]
  rfl

end Flight

end CutOverlaps.History.Junction
end
