import CutOverlaps.JunctionVertices

/-! Keep only witnesses that see no previous success. At least half
of each charged probability survives when the preceding cumulative fee is small. -/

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

variable {color : Word A n → Fin N} {Q : ℝ}

variable {I : Finset ℕ} {V : ℕ → Set (Word A n)} {P : ℝ}

def first_success (S : Similarities A E) (t b : ℝ) (V : ℕ → Set (Word A n))
    (G : Set (Path A)) (I : Finset ℕ) (j : ℕ) :=
  (G \ history S t b V I) ∩ success S (level j-t) b (V j)

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nonempty A] in
theorem first_charge (q : Outbound p S a) (pb : 0 ≤ b)
    (m : MeasurableSet G) (fin : F.Finite)
    (paint : Painted p S o F color c C τ) (pC : 1 ≤ C)
    (length : ∀ v ∈ F, spanCost S (List.ofFn v) ≤ Q)
    (ev : V = vertices p S F t b τ G)
    (gap : ∀ i ∈ I, level i + b + Q ≤ level j)
    (small : C * ((1+b/a)^2 * ∑ i ∈ I, price p (V i)) ≤ τ) :
    2*τ * price p (V j) ≤ (1+b/a) * p.μ.real (first_success S t b V G I j) := by
  have inc : ∀ i, V i ⊆ F := by rw [ev]; exact fun _ _ h => h.1
  let H := history S t b V I
  have mh := history_m S t b V I
  apply recenter_charge q pb (fin.subset (inc j)) (m.diff mh)
  intro v hv
  have h := (paint _ (inc j hv)).2 _ (witness_m S (level j-t) b v mh)
  have l := history_joint q pb t (V := V) (fun i _ w hw => length _ (inc i hw)) gap v
  have hi := h.1.trans (add_le_add_left
    ((mul_le_mul_of_nonneg_left l (zero_le_one.trans pC)).trans small) _)
  have big : 4*τ ≤ Bridge.outside p v (witness S (level j-t) b v G) := by
    rw [ev] at hv
    exact hv.2
  have sub : witness S (level j-t) b v G ⊆ witness S (level j-t) b v (G \ H) ∪
      witness S (level j-t) b v H := by
    rintro x ⟨k,e,g⟩
    by_cases a : endpoint k v x ∈ H
    · exact Or.inr ⟨k,e,a⟩
    exact Or.inl ⟨k,e,g,a⟩
  have u := big.trans ((outside_mono _ _ sub).trans (outside_sub ..))
  linarith only [u,hi]

end Flight

end CutOverlaps.History.Junction
end

/-! Different first successful levels see disjoint terminal events. -/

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

variable {color : Word A n → Fin N} {Q : ℝ}

variable {I : Finset ℕ} {V : ℕ → Set (Word A n)} {P : ℝ}

def beforeSet (I : Finset ℕ) (j : ℕ) := I.filter (· < j)

theorem before_mem : i ∈ beforeSet I j ↔ i ∈ I ∧ i < j := Finset.mem_filter

theorem proper (h : j ∈ I) : beforeSet I j ⊂ I :=
  ⟨Finset.filter_subset _ _,fun l => (before_mem.mp (l h)).2.false⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nonempty A] in
theorem first_cost (p : Law A) (S : Similarities A E) (t b : ℝ) (V : ℕ → Set (Word A n))
    (m : MeasurableSet G) (I : Finset ℕ) :
    ∑ j ∈ I, p.μ.real (first_success S t b V G (beforeSet I j) j) ≤ p.μ.real G := by
  let T := fun j => first_success S t b V G (beforeSet I j) j
  have h {i j : ℕ} (hi : i ∈ I) (le : i < j) : Disjoint (T i) (T j) :=
    disjoint_left.mpr fun _ x y => y.1.2
      (mem_iUnion₂.mpr ⟨i,before_mem.mpr ⟨hi,le⟩,x.2⟩)
  have g : (I : Set ℕ).Pairwise (fun i j => Disjoint (T i) (T j)) := by
    intro i hi j hj ne
    exact (lt_or_gt_of_ne ne).elim (h hi) (fun u => (h hj u).symm)
  have q (j : ℕ) : MeasurableSet (T j) :=
    (m.diff (history_m ..)).inter (success_m ..)
  rw [←measureReal_biUnion_finset (μ := p.μ) (s := I) g (fun j _ => q j)]
  exact measureReal_mono (iUnion₂_subset fun _ _ _ e => e.1.1)

end Flight

end CutOverlaps.History.Junction
end

/-! Induct on an arbitrary finite spacing class. All its shorter
subsets have already passed the reserve test when charging the next index. -/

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

variable {color : Word A n → Fin N} {Q : ℝ}

variable {I : Finset ℕ} {V : ℕ → Set (Word A n)} {P : ℝ}

def Separated (b Q : ℝ) (I : Finset ℕ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i < j → level i + b + Q ≤ level j

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nonempty A] in
theorem class_fee (q : Outbound p S a) (pb : 0 ≤ b)
    (m : MeasurableSet G) (fin : F.Finite)
    (paint : Painted p S o F color c C τ) (pC : 1 ≤ C) (pt : 0 < τ)
    (length : ∀ v ∈ F, spanCost S (List.ofFn v) ≤ Q)
    (ev : V = vertices p S F t b τ G)
    (cost : (1+b/a) * p.μ.real G ≤ 2*τ * P)
    (small : C * ((1+b/a)^2 * P) ≤ τ)
    (gap : Separated b Q I) :
    ∑ j ∈ I, price p (V j) ≤ P := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    have bC : 0 ≤ C := zero_le_one.trans pC
    have z : 0 ≤ 1+b/a := by have := q.here.pos; positivity
    apply (mul_le_mul_iff_right₀ (show 0 < 2*τ by positivity)).mp
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (first_cost p S t b V m I) z).trans cost)
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum (fun j hj => first_charge q pb m fin paint pC length ev ?_ ?_)
    · intro i hi
      exact gap i (before_mem.mp hi).1 j hj (before_mem.mp hi).2
    have l := ih _ (proper hj) (fun i hi k hk => gap i (before_mem.mp hi).1 k (before_mem.mp hk).1)
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left l (sq_nonneg _)) bC).trans small

end Flight

end CutOverlaps.History.Junction
end

/-! Spacing arithmetic in natural logarithmic units. The number of
residue classes is at most a fixed multiple of the target length. -/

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

variable {color : Word A n → Fin N} {Q : ℝ}

variable {I : Finset ℕ} {V : ℕ → Set (Word A n)} {P : ℝ}

theorem apart {d i j : ℕ} (h : i < j) (r : i % d = j % d) : i+d ≤ j := by
  have u := Nat.mod_add_div i d
  have v := Nat.mod_add_div j d
  have q : i/d < j/d := by
    by_contra! l
    have := Nat.mul_le_mul_left d l
    omega
  have s := Nat.mul_le_mul_left d q
  rw [Nat.mul_succ] at s
  omega

theorem spacing (pb : 0 ≤ b) (Q : ℝ) :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, 0 < n → ∀ i j : ℕ, i < j → i%(d*n)=j%(d*n) →
      level i+b+Q*n ≤ level j := by
  obtain ⟨d,g⟩ := late (b+Q)
  refine ⟨d+1, Nat.succ_pos _, fun n pn i j l e => ?_⟩
  have h := g (d+1) (Nat.le_succ d)
  have a : (i:ℝ) + (d+1:ℝ)*n ≤ j := by exact_mod_cast apart l e
  have t := mul_le_mul_of_nonneg_right a (show 0 ≤ Real.log 4 by exact Real.log_nonneg (by norm_num))
  have u := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)
  have v := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ n by exact_mod_cast pn) pb
  unfold level at *
  push_cast at u
  linarith only [t,u,v]

theorem class_sum {f : ℕ → ℝ} {d : ℕ} (pos : 0 < d)
    (space : ∀ i j : ℕ, i < j → i%d=j%d → level i+b+Q ≤ level j)
    (charge : ∀ s, Separated b Q s → ∑ i ∈ s, f i ≤ P)
    (s : Finset ℕ) :
    ∑ i ∈ s, f i ≤ d*P := by
  have maps : ∀ i ∈ s, i%d ∈ Finset.range d :=
    fun i _ => Finset.mem_range.mpr (Nat.mod_lt _ pos)
  rw [←Finset.sum_fiberwise_of_maps_to maps f]
  have h (r) : ∑ i ∈ s.filter (fun i => i%d=r), f i ≤ P := by
    apply charge
    intro i hi j hj l
    exact space i j l ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  exact (Finset.sum_le_sum (s := Finset.range d) (fun r _ => h r)).trans_eq
    (by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul])

end Flight

end CutOverlaps.History.Junction
end

/-! Cover an initial finite list by the whole retained family.
Its cost is charged independently of the spacing-class estimate. -/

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

variable {color : Word A n → Fin N} {Q : ℝ}

variable {I : Finset ℕ} {V : ℕ → Set (Word A n)} {P : ℝ}

def initial (J : ℕ) (F : Set (Word A n)) (V : ℕ → Set (Word A n)) (j : ℕ) :=
  if j < J then F else V j

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem subsidy (p : Law A) (J : ℕ) (F : Set (Word A n))
    (V : ℕ → Set (Word A n)) (s : Finset ℕ) :
    ∑ j ∈ s, price p (initial J F V j) ≤ J + ∑ j ∈ s, price p (V j) := by
  have h : ∀ j, price p (initial J F V j) ≤
      (if j < J then 1 else 0) + price p (V j) := by
    intro j
    rw [initial]
    by_cases l : j < J
    · rw [if_pos l,if_pos l]
      exact measureReal_le_one.trans (le_add_of_nonneg_right measureReal_nonneg)
    simp only [if_neg l,zero_add,le_refl]
  refine (Finset.sum_le_sum (s := s) (fun j _ => h j)).trans ?_
  rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact add_le_add_left (Nat.cast_le.mpr ((Finset.card_le_card
    (show s.filter (· < J) ⊆ Finset.range J from fun _ h =>
      Finset.mem_range.mpr (Finset.mem_filter.mp h).2)).trans_eq (Finset.card_range J))) _

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] in
theorem initial_cover {J : ℕ}
    (inc : ∀ j, V j ⊆ F)
    (h : ∀ j : ℕ, J ≤ j → ∀ v ∈ F, ∀ w ∈ F, color v = color w →
      band S p W o c₁ C₁ j v w → v ∈ V j ∨ w ∈ V j) :
    covers S p W o c₁ C₁ F color (initial J F V) := by
  refine ⟨fun j => ?_,fun j v hv w hw eq g => ?_⟩
  · rw [initial]
    split
    · exact subset_rfl
    exact inc _
  rw [initial]
  split
  · exact Or.inl hv
  exact h _ (by omega) _ hv _ hw eq g

end Flight

end CutOverlaps.History.Junction
end

/-! Set the reserve threshold once for all classes, before choosing
the large reverse window, and absorb the fixed initial fee. -/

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

variable {color : Word A n → Fin N} {Q : ℝ}

variable {I : Finset ℕ} {V : ℕ → Set (Word A n)} {P : ℝ}

theorem class_budget {d : ℕ} (pd : 0 < d) (pa : 0 < a) (pb : 0 ≤ b)
    (pC : 1 ≤ C) (pt : 0 < τ) (pe : 0 < ε) :
    ∃ P η : ℝ, 0 < η ∧ C * ((1+b/a)^2 * P) ≤ τ ∧
      (∀ m : ℝ, m ≤ η → (1+b/a) * m ≤ 2*τ*P) ∧
      ∀ J : ℕ, ∀ᶠ n : ℕ in atTop, (J:ℝ) + ↑(d*n)*P ≤ ε*n := by
  let M := 1+b/a
  have pm : 0 < M := by unfold M; positivity
  have c : 0 < C := zero_lt_one.trans_le pC
  let P := min (τ / (C*M^2)) (ε/2/d)
  have pP : 0 < P := by unfold P; positivity
  refine ⟨P,2*τ*P/M,by positivity,?_,?_,?_⟩
  · rw [←mul_assoc,mul_comm]
    exact (le_div_iff₀ (mul_pos c (pow_pos pm 2))).mp (min_le_left _ _)
  · intro m h
    rw [mul_comm]
    exact (le_div_iff₀ pm).mp h
  intro J
  filter_upwards [eventually_ge_atTop ⌈(J:ℝ)/(ε/2)⌉₊] with n hn
  have l := (div_le_iff₀ (half_pos pe)).mp
    ((Nat.le_ceil ((J:ℝ)/(ε/2))).trans (Nat.cast_le.mpr hn))
  have g : P*d ≤ ε/2 := (le_div_iff₀ (Nat.cast_pos.mpr pd : (0:ℝ)<d)).mp (min_le_right _ _)
  push_cast
  linarith only [l,mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (α := ℝ) n)]

end Flight

end CutOverlaps.History.Junction
end

/-! Every admissibly colored, cost-bounded retained family has
covers of sublinear total mass. This argument is uniform over all such families. -/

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

variable {color : Word A n → Fin N} {Q : ℝ}

variable {I : Finset ℕ} {V : ℕ → Set (Word A n)} {P : ℝ}

theorem paid_covers (d : IntegrableWords p S) (w : S.stable p W)
    (lt : W < (S.carrier p).direction) (strict : S.StrictAt p W) (bridges : S.CommonPieces p)
    (po : o ∈ S.carrier p) (p1 : 0 < c₁) (p2 : 0 < C₁)
    (pc : 0 < c) (pC : 1 ≤ C) (pt : 0 < τ) (pe : 0 < ε) (Q : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : ℕ} (F : Set (Word A n)) (color : Word A n → Fin L),
      F.Finite → Painted p S o F color c C τ → (∀ v ∈ F, spanCost S (List.ofFn v) ≤ Q*n) →
        ∃ V, covers S p W o c₁ C₁ F color V ∧
          ∀ I : Finset ℕ, ∑ j ∈ I, price p (V j) ≤ ε*n := by
  obtain ⟨a,f,r⟩ := crossings d
  have pC' : 0 < C := zero_lt_one.trans_le pC
  obtain ⟨b,hb,pb⟩ :=
    ((enough f (div_pos pt pC')).and (eventually_ge_atTop (0:ℝ))).exists
  have small (t : ℝ) (ht : 0 ≤ t) : C * p.μ.real (miss (front S) t b) ≤ τ := by
    rw [mul_comm]
    exact (le_div_iff₀ pC').mp (hb t ht)
  obtain ⟨l,pl,space⟩ := spacing pb Q
  obtain ⟨P,η,ph,cap,pay,late⟩ := class_budget pl f.here.pos pb pC pt pe
  obtain ⟨J,h⟩ := vertex_families d w lt strict bridges po p1 p2 pc pC pt ph f r pb small
  filter_upwards [late J,eventually_gt_atTop 0] with n ln pn L F col fin paint length
  obtain ⟨t,G,mG,g,hG⟩ := h F col fin paint
  let V := vertices p S F t b τ G
  have z (I : Finset ℕ) (gap : Separated b (Q*n) I) :
      ∑ i ∈ I, price p (V i) ≤ P :=
    class_fee f pb mG fin paint pC pt length rfl (pay _ g) cap gap
  refine ⟨initial J F V,initial_cover (fun _ _ y => y.1) hG,fun I => ?_⟩
  exact (subsidy p J F V I).trans
    ((add_le_add_right (class_sum (Nat.mul_pos pl pn) (space n pn) z I) _).trans ln)

end Flight

end CutOverlaps.History.Junction
end

/-! A single nonnegative variable controls the raw length, geometric
loss and word surprise, all in natural units. -/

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

variable {color : Word A n → Fin N} {Q : ℝ}

variable {I : Finset ℕ} {V : ℕ → Set (Word A n)} {P : ℝ}

variable {code : WordCode p S N}

def totalLoad (code : WordCode p S N) (n : ℕ) (x : Path A) :=
  (code.size n x:ℝ) + front S n x + info p.μ (reading A n) x * Real.log 2

def tariff (code : WordCode p S N) :=
  code.mean + Trip.chi p S.ρ + Report.H p.μ (letter A) * Real.log 2

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nonempty A] in
theorem tariff_pos (d : IntegrableWords p S) (code : WordCode p S N) :
    0 < tariff code := by
  have h : 0 ≤ Report.H p.μ (letter A) := integral_nonneg (fun _ => bits_nn _ _ _)
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos code.mean_nn d.positive_chi)
    (mul_nonneg h log_two_pos.le)

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nonempty A] in
theorem front_expect (d : IntegrableWords p S) (n : ℕ) :
    Integrable (front S n) p.μ ∧ (∫ x, front S n x ∂p.μ) = n * Trip.chi p S.ρ := by
  have eq : front S n = Drift.total (shift 1) S.loss n := by
    funext x
    simpa only [depth,radius,one_mul,Real.log_one,sub_zero] using
      S.log_depth zero_lt_one n x
  rw [eq]
  refine ⟨Drift.total_integrable p.erg.toMeasurePreserving d.clock n,?_⟩
  by_cases h : n = 0
  · simp [h,Drift.total]
  have e := Average.average_integral p.erg.toMeasurePreserving S.loss_m d.clock
    n (Nat.pos_of_ne_zero h)
  unfold Average.avg at e
  rw [integral_div,div_eq_iff (Nat.cast_ne_zero.mpr h),mul_comm] at e
  exact e

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nonempty A] in
theorem load_price (d : IntegrableWords p S) (code : WordCode p S N) (n : ℕ) :
    Integrable (totalLoad code n) p.μ ∧ (∫ x, totalLoad code n x ∂p.μ) ≤ n * tariff code := by
  obtain ⟨a,b⟩ := front_expect d n
  obtain ⟨h,l⟩ := WordInfo.length_cost (fun _ => Report.H p.μ (letter A))
    (fun i => cost_pull (p.moves i) d.paid)
    (fun i => (h_pull (p.moves i) (letter A)).le) n
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at l
  have c := code.length_integrable n
  have q := (show Integrable _ _ from h).mul_const (Real.log 2)
  refine ⟨(c.add a).add q,?_⟩
  unfold totalLoad
  have ca : Integrable (fun x => (code.size n x:ℝ) + front S n x) p.μ := c.add a
  rw [integral_add ca q,integral_add c a,code.length_mean,b,integral_mul_const,
    tariff,mul_add,mul_add,←mul_assoc (n:ℝ) (Report.H _ _)]
  exact add_le_add_right (mul_le_mul_of_nonneg_right l log_two_pos.le) _

end Flight

end CutOverlaps.History.Junction
end

/-! The word report agrees exactly with the exterior denominator.
The exponential cutoff is therefore in nats, not bits. -/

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

variable {color : Word A n → Fin N} {Q : ℝ}

variable {I : Finset ℕ} {V : ℕ → Set (Word A n)} {P : ℝ}

variable {code : WordCode p S N}

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [MeasurableSpace A] in
theorem block_inj (i : ℕ) (x y : Path A) :
    chunk i x = chunk i y ↔ block 0 i x = block 0 i y := by
  rw [←Scheme.letters,←Scheme.letters]
  exact List.ofFn_inj

omit [Nonempty A] in
theorem letter_mass (p : Law A) (n : ℕ) (x : Path A) :
    mass p.μ (reading A n) (reading A n x) = Bridge.mass p (block 0 n x) := by
  have e : (reading A n).fibre (reading A n x) = {y | block 0 n y = block 0 n x} :=
    Set.ext (fun y => block_inj n y x)
  rw [mass,e]
  rfl

def admissible (code : WordCode p S N) (Q : ℝ) (v : Word A n) : Prop :=
  ((code.serial (List.ofFn v)).length : ℝ) + spanCost S (List.ofFn v) ≤ Q*n ∧
    Real.exp (-(Q*n)) ≤ Bridge.mass p v

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nonempty A] in
theorem raw_nn (d : IntegrableWords p S) (code : WordCode p S N) (n : ℕ) (x : Path A) :
    0 ≤ (code.size n x:ℝ) + front S n x := by
  obtain ⟨a,f,_⟩ := crossings d
  exact add_nonneg (Nat.cast_nonneg _) ((mul_nonneg (Nat.cast_nonneg _) f.here.pos.le).trans
    (f.here.lower n x))

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nonempty A] in
theorem supplies (d : IntegrableWords p S) (code : WordCode p S N) (n : ℕ) (Q : ℝ) :
    ∀ᵐ x ∂p.μ, totalLoad code n x ≤ Q*n → admissible code Q (block 0 n x) := by
  filter_upwards [live p.μ (reading A n)] with x hx e
  unfold totalLoad at e
  refine ⟨?_,?_⟩
  · rw [Scheme.letters]
    exact (le_add_of_nonneg_right (mul_nonneg (bits_nn _ _ _) log_two_pos.le)).trans e
  have u := (le_add_of_nonneg_left (raw_nn d code n x)).trans e
  rw [info,bits,div_mul_cancel₀ _ log_two_pos.ne'] at u
  rw [←letter_mass,←Real.exp_log hx]
  exact Real.exp_le_exp.mpr (neg_le.mp u)

end Flight

end CutOverlaps.History.Junction
end
