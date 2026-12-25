import CutOverlaps.RotationResampling

/-! A word property is available if every sufficiently large subset
of the reference law supports some probability with that property.
The witnessing probability may depend on the subset. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
variable {X I : Type*} [Fintype X] [Fintype I] {u v : X → ℝ}
    {P : (X → ℝ) → Prop} {F : X → ℝ} {s t L : ℝ} {T : Set X}

def law (u : X → ℝ) := (∀ x, 0 ≤ u x) ∧ ∑ x, u x = 1

def mean (u F : X → ℝ) := ∑ x, u x * F x

def cost (u : X → ℝ) (T : Set X) := ∑ x, if x ∈ T then u x else 0

def rich (u : X → ℝ) (s : ℝ) (P : (X → ℝ) → Prop) :=
  ∀ T : Set X, cost u T ≤ s → ∃ v : X → ℝ, law v ∧ P v ∧ ∀ x ∈ T, v x = 0

def point (x : X) (y : X) := if x = y then (1:ℝ) else 0

theorem point_law (x : X) : law (point x) := by
  refine ⟨fun y => ?_,?_⟩
  · unfold point
    split <;> simp
  simp [point]

theorem point_mean (x : X) (F : X → ℝ) : mean (point x) F = F x := by
  simp [mean,point]

theorem law.mean_nn (h : law u) (nn : ∀ x, 0 ≤ F x) : 0 ≤ mean u F :=
  Finset.sum_nonneg fun x _ => mul_nonneg (h.1 x) (nn x)

theorem law.mean_le (h : law u) (ok : ∀ x, u x ≠ 0 → F x ≤ t) :
    mean u F ≤ t := by
  calc
    _ ≤ ∑ x, u x * t := by
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases z : u x = 0
      · rw [z,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (ok x z) (h.1 x)
    _ = t := by rw [← Finset.sum_mul,h.2,one_mul]

theorem law.choose [Nonempty X] (h : law u) (F : X → ℝ) :
    ∃ x, F x ≤ mean u F := by
  obtain ⟨x,_,low⟩ := Finset.exists_min_image Finset.univ F Finset.univ_nonempty
  refine ⟨x,?_⟩
  calc
    F x = ∑ y, u y * F x := by rw [←Finset.sum_mul,h.2,one_mul]
    _ ≤ mean u F := Finset.sum_le_sum fun y hy =>
      mul_le_mul_of_nonneg_left (low y hy) (h.1 y)

theorem law.prefer (h : law u) (F : X → ℝ) (floor : ℝ) (ok : ∀ x, floor ≤ F x) :
    floor ≤ mean u F := by
  calc
    floor = ∑ y, u y * floor := by rw [←Finset.sum_mul,h.2,one_mul]
    _ ≤ mean u F := Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (ok y) (h.1 y)

end Offer
end CutOverlaps.Dictionary.MetricCode
end

/-! A deterministic minimization replaces the repeated coin draws.
A success halves a penalty, and lack of a cheap point forces the
existence of a good law cheap enough to pay for the remaining half. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
variable {X I : Type*} [Fintype X] [Fintype I] {u v : X → ℝ}
    {P : (X → ℝ) → Prop} {F : X → ℝ} {s t L : ℝ} {T : Set X}

def decay (s : ℝ) := 1-s/2

theorem rare (h : law u) (pos : 0 < L)
    (no : ∀ x, mean u F + L * decay s < F x + L) :
    cost u {x | mean u F + (L * decay s - L/2) < F x} ≤ s := by
  let T := {x | mean u F + (L * decay s - L/2) < F x}
  let b := mean u F + L * decay s - L
  have one (x : X) :
      u x * b + (if x ∈ T then u x else 0) * (L/2) ≤ u x * F x := by
    by_cases hx : x ∈ T
    · rw [if_pos hx,←mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (h.1 x)
      have le : mean u F + (L * decay s - L/2) < F x := hx
      unfold b
      linarith only [le]
    rw [if_neg hx,zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (no x).le) (h.1 x)
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun x _ => one x)
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,h.2,one_mul] at bound
  change b + cost u T * (L/2) ≤ mean u F at bound
  refine le_of_mul_le_mul_right ?_ (half_pos pos)
  unfold b decay at bound
  change cost u T * (L/2) ≤ s * (L/2)
  linarith only [bound]

theorem choice (h : law u) (yes : rich u s P) (F : X → ℝ) (pos : 0 < L) :
    (∃ x, F x + L ≤ mean u F + L * decay s) ∨
      ∃ v, law v ∧ P v ∧ mean v F + L/2 ≤ mean u F + L * decay s := by
  by_cases cheap : ∃ x, F x + L ≤ mean u F + L * decay s
  · exact Or.inl cheap
  push Not at cheap
  obtain ⟨v,hv,hp,hz⟩ := yes _ (rare h pos cheap)
  refine Or.inr ⟨v,hv,hp,?_⟩
  have le : mean v F ≤ mean u F + (L * decay s - L/2) :=
    hv.mean_le fun x nz => le_of_not_gt fun gt => nz (hz x gt)
  linarith only [le]

end Offer
end CutOverlaps.Dictionary.MetricCode
end

/-! The product test is linear in each of its input distributions. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
variable {X I : Type*} [Fintype X] [Fintype I] {u v : X → ℝ}
    {P : (X → ℝ) → Prop} {F : X → ℝ} {s t L : ℝ} {T : Set X}
variable {q : I → X → ℝ}

def product (q : I → X → ℝ) (w : I → X) := ∏ i, q i (w i)

theorem product_law [DecidableEq I] (h : ∀ i, law (q i)) : law (product q) := by
  refine ⟨fun _ => Finset.prod_nonneg fun i _ => (h i).1 _,?_⟩
  unfold product
  rw [← Fintype.prod_sum (κ := fun _ : I => X) q]
  simp only [fun i => (h i).2,Finset.prod_const_one]

variable [DecidableEq I]

def response (q : I → X → ℝ) (i : I) (F : (I → X) → ℝ) (x : X) :=
  ∑ w : I → X, if w i = x then (∏ j ∈ Finset.univ.erase i, q j (w j)) * F w else 0

theorem update (q : I → X → ℝ) (i : I) (F : (I → X) → ℝ) (v : X → ℝ) :
    mean (product (Function.update q i v)) F = mean v (response q i F) := by
  unfold mean response
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold product
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
  have eq : ∏ j ∈ Finset.univ.erase i, Function.update q i v j (w j) =
      ∏ j ∈ Finset.univ.erase i, q j (w j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [eq,mul_assoc]
  simp

theorem unchanged (q : I → X → ℝ) (i : I) (F : (I → X) → ℝ) :
    mean (product q) F = mean (q i) (response q i F) := by
  rw [←update, Function.update_eq_self]

end Offer
end CutOverlaps.Dictionary.MetricCode
end

/-! Replacing one coordinate. An unavailable position still
admits a deterministic value at most as costly as its mean. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
variable {X I : Type*} [Fintype X] [Fintype I] {u v : X → ℝ}
    {P : (X → ℝ) → Prop} {F : X → ℝ} {s t L : ℝ} {T : Set X}
variable [DecidableEq I] [Nonempty X] {q : I → X → ℝ} {G : (I → X) → ℝ}
    {S V W : Finset I} {i : I}

def turn (s : ℝ) (S : Finset I) (i : I) := if i ∈ S then decay s else 1

omit [Fintype I] in
theorem turn_pos (hs : s ≤ 1) (S : Finset I) (i : I) : 0 < turn s S i := by
  unfold turn decay
  split <;> linarith

theorem slot (i : I) (h : law (q i)) (ready : i ∈ S → rich (q i) s P)
    (G : (I → X) → ℝ) (pos : 0 < L) :
    (∃ x, mean (product (Function.update q i (point x))) G + L ≤
      mean (product q) G + L * turn s S i) ∨
    ∃ v, law v ∧ P v ∧ mean (product (Function.update q i v)) G + L/2 ≤
      mean (product q) G + L * turn s S i := by
  by_cases available : i ∈ S
  · simp only [turn,if_pos available,update,point_mean,unchanged q i G]
    exact choice h (ready available) _ pos
  obtain ⟨x,le⟩ := h.choose (response q i G)
  refine Or.inl ⟨x,?_⟩
  rw [update,point_mean,unchanged q i G,turn,if_neg available,mul_one]
  exact add_le_add_left le _

def settled (P : (X → ℝ) → Prop) (q : I → X → ℝ) (W V : Finset I) :=
  V ⊆ W ∧ (∀ i ∈ V, P (q i)) ∧ (∀ i ∈ W, i ∉ V → ∃ x, q i = point x)

omit [Fintype I] [Fintype X] [Nonempty X] in
theorem settled.success (h : settled P q W V) (ok : P v) :
    settled P (Function.update q i v) (insert i W) (insert i V) := by
  refine ⟨Finset.insert_subset_insert i h.1,?_,?_⟩
  · intro j hj
    by_cases eq : j = i
    · rw [eq,Function.update_self];exact ok
    rw [Function.update_of_ne eq]
    exact h.2.1 j ((Finset.mem_insert.mp hj).resolve_left eq)
  intro j hj no
  have ne := (not_or.mp (mt Finset.mem_insert.mpr no)).1
  rw [Function.update_of_ne ne]
  exact h.2.2 j ((Finset.mem_insert.mp hj).resolve_left ne) (not_or.mp (mt Finset.mem_insert.mpr no)).2

omit [Fintype I] [Fintype X] [Nonempty X] in
theorem settled.skip (h : settled P q W V) (hi : i ∉ W) (x : X) :
    settled P (Function.update q i (point x)) (insert i W) V := by
  refine ⟨h.1.trans (Finset.subset_insert _ _),?_,?_⟩
  · intro j hj
    rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ h.1 hj))]
    exact h.2.1 j hj
  intro j hj no
  by_cases eq : j = i
  · rw [eq,Function.update_self]
    exact ⟨x,rfl⟩
  rw [Function.update_of_ne eq]
  exact h.2.2 j ((Finset.mem_insert.mp hj).resolve_left eq) no

end Offer
end CutOverlaps.Dictionary.MetricCode
end

/-! Choose an entire independent product, replacing each coordinate
once. The resulting penalty records the exact number of chosen laws. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
variable {X I : Type*} [Fintype X] [Fintype I] {u v : X → ℝ}
    {P : (X → ℝ) → Prop} {F : X → ℝ} {s t L : ℝ} {T : Set X}
variable [DecidableEq I] [Nonempty X] {q : I → X → ℝ} {G : (I → X) → ℝ}
    {S V W : Finset I} {i : I}

omit [Fintype I] [Nonempty X] in
theorem still (h : ∀ j, law (q j)) (hv : law v) (i j : I) :
    law (Function.update q i v j) := by
  by_cases e : j = i
  · rw [e,Function.update_self];exact hv
  rw [Function.update_of_ne e]
  exact h j

omit [Fintype I] [Fintype X] [Nonempty X] in
theorem agrees {q y : I → X → ℝ} (h : ∀ j ∉ W, y j = q j) (i : I) (v : X → ℝ) :
    ∀ j ∉ insert i W, Function.update y i v j = q j := by
  intro j hj
  rw [Function.update_of_ne (not_or.mp (mt Finset.mem_insert.mpr hj)).1]
  exact h j (not_or.mp (mt Finset.mem_insert.mpr hj)).2

theorem choose (lawful : ∀ i, law (q i)) (hs : s ≤ 1)
    (ready : ∀ i ∈ S, rich (q i) s P) (G : (I → X) → ℝ) (W : Finset I) (pos : 0 < L) :
    ∃ y V, (∀ i, law (y i)) ∧ settled P y W V ∧ (∀ i ∉ W, y i = q i) ∧
      mean (product y) G + L * (1/2:ℝ)^V.card ≤
        mean (product q) G + L * ∏ i ∈ W, turn s S i := by
  induction W using Finset.induction_on generalizing L with
  | empty =>
    exact ⟨q,∅,lawful,by simp [settled],by simp,by simp⟩
  | @insert i W hi ih =>
    obtain ⟨y,V,hy,ok,off,low⟩ := ih (mul_pos pos (turn_pos hs S i))
    have fresh : i ∈ S → rich (y i) s P := by rw [off i hi];exact ready i
    have bonus := mul_pos pos (pow_pos (show (0:ℝ) < 1/2 by norm_num) V.card)
    rw [Finset.prod_insert hi,←mul_assoc]
    rw [mul_right_comm L (turn s S i) ((1/2:ℝ)^V.card)] at low
    rcases slot i (hy i) fresh G bonus with ⟨x,take⟩ | ⟨v,hv,hp,take⟩
    · exact ⟨_,V,still hy (point_law x) i,ok.skip hi x,agrees off i _,take.trans low⟩
    refine ⟨_,insert i V,still hy hv i,ok.success hp,agrees off i _,?_⟩
    rw [Finset.card_insert_of_notMem (fun hx => hi (ok.1 hx)),pow_succ,←mul_assoc,
      mul_one_div]
    exact take.trans low

end Offer
end CutOverlaps.Dictionary.MetricCode
end

/-! A prescribed number of successful choices suffices. The bound
on available positions is independent of the cost function. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
variable {X I : Type*} [Fintype X] [Fintype I] {u v : X → ℝ}
    {P : (X → ℝ) → Prop} {F : X → ℝ} {s t L : ℝ} {T : Set X}
variable [DecidableEq I] [Nonempty X] {q : I → X → ℝ} {G : (I → X) → ℝ}
    {S V W : Finset I} {i : I}

theorem turns (s : ℝ) (S : Finset I) : ∏ i, turn s S i = (decay s)^S.card := by
  rw [show (∏ i, turn s S i) = ∏ i, if i ∈ S then decay s else 1 by rfl,
    Finset.prod_ite_mem Finset.univ S (fun _ => decay s),Finset.univ_inter,Finset.prod_const]

theorem budget (ps : 0 < s) (hs : s ≤ 1) (l : ℕ) :
    ∃ m : ℕ, ∀ k ≥ m, (2:ℝ)^l * decay s ^ k ≤ 1/4 := by
  have low : 0 ≤ decay s := by unfold decay;linarith
  have high : decay s < 1 := by unfold decay;linarith
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one low high).const_mul ((2:ℝ)^l)
  rw [mul_zero] at h
  exact eventually_atTop.1 (h.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4)))

theorem enough_slots (lawful : ∀ i, law (q i)) (hs : s ≤ 1)
    (ready : ∀ i ∈ S, rich (q i) s P) (cost_nn : ∀ w, 0 ≤ G w)
    (cheap : mean (product q) G ≤ 1/4) {l : ℕ}
    (many : (2:ℝ)^l * decay s ^ S.card ≤ 1/4) :
    ∃ y V, (∀ i, law (y i)) ∧ settled P y Finset.univ V ∧ l ≤ V.card ∧
      mean (product y) G ≤ 1/2 := by
  obtain ⟨y,V,hy,ok,_,low⟩ := choose lawful hs ready G Finset.univ
    (pow_pos (by norm_num : (0:ℝ) < 2) l)
  rw [turns] at low
  have cap : mean (product y) G + (2:ℝ)^l * (1/2:ℝ)^V.card ≤ 1/2 := by
    linarith only [low,cheap,many]
  refine ⟨y,V,hy,ok,?_,(le_add_of_nonneg_right (by positivity)).trans cap⟩
  by_contra! few
  have le : (1:ℝ) ≤ 2^l * (1/2:ℝ)^V.card := by
    have bound := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) few.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (by positivity))
    rw [←mul_pow,show (2:ℝ)*(1/2) = 1 by norm_num,one_pow]
  linarith only [cap,le,(product_law hy).mean_nn cost_nn]

end Offer
end CutOverlaps.Dictionary.MetricCode
end

/-! Reducing a rich ordinary word law to every sufficiently
available conditional law. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] (p : Process A) {m n a b r k : ℕ} {u : Word A m} {v : Word A n} {D η ε τ : ℝ}
    {P : (Word A n → ℝ) → Prop}

omit [MeasurableSingletonClass A] [Nonempty A] in
theorem compare (e : Edge A r) (D : ℝ) (T : Set (Word A n)) :
    cost (mass p) T ≤ D * cost (inside p e) T + Redraw.loss p D n e := by
  unfold cost Redraw.loss
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases h : v ∈ T
  · rw [if_pos h,if_pos h,← sub_le_iff_le_add']
    exact le_max_right _ _
  rw [if_neg h,if_neg h,mul_zero,zero_add]
  exact le_max_left _ _

omit [MeasurableSingletonClass A] [Nonempty A] in
theorem inherit_rich (yes : rich (mass p) (η+η) P) (big : 1 ≤ D)
    {E : Fin k → Edge A r} {i : Fin k} (ok : i ∈ Redraw.available p D η n E) :
    rich (inside p (E i)) (η/D) P := by
  intro T low
  have pd := zero_lt_one.trans_le big
  apply yes
  refine (compare p (E i) D T).trans (add_le_add ?_ (Finset.mem_filter.mp ok).2)
  exact (mul_le_mul_of_nonneg_left low pd.le).trans_eq (mul_div_cancel₀ _ pd.ne')

theorem inside_law (hp : p.Positive) (n : ℕ) (e : Edge A r) :
    law (fun v : Word A n => inside p e v) :=
  ⟨inside_nn p e,inside_one p hp n e⟩

theorem outside_law (hp : p.Positive) (n r k : ℕ) :
    law (fun E : Fin (k+1) → Edge A r => Bind.outside p n E) :=
  ⟨outside_nn p n,outside_total p hp n r k⟩

def word (E : Fin k → Edge A r) (w : Run A n k) :=
  pack A (pad n r) k (frames A k n r (E,w))

def wordEquiv (A : Type*) (n r k : ℕ) :
    (Fin k → Edge A r) × Run A n k ≃ Word A (size (pad n r) k) :=
  (frames A k n r).trans (pack A (pad n r) k)

def reject (T : Set (Word A (size (pad n r) k))) (E : Fin k → Edge A r)
    (w : Run A n k) := if word E w ∈ T then (1:ℝ) else 0

def risk (T : Set (Word A (size (pad n r) k))) (E : Fin k → Edge A r) :=
  mean (product (fun i => inside p (E i))) (reject T E)

end Offer
end CutOverlaps.Dictionary.MetricCode
end

/-! Select a boundary tuple with enough opportunities and small
conditional cost. The deleted set is tested against the true law. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] (p : Process A) {m n a b r k : ℕ} {u : Word A m} {v : Word A n} {D η ε τ : ℝ}
    {P : (Word A n → ℝ) → Prop}
variable {T : Set (Word A (size (pad n r) (k+1)))}

omit [MeasurableSingletonClass A] [Nonempty A] in
theorem risk_le (T : Set (Word A (size (pad n r) (k+1)))) :
    (∑ E, Bind.outside p n E * risk p T E) ≤ cost (mass p) T + variation p n r k := by
  rw [cost,← Equiv.sum_comp (wordEquiv A n r (k+1)), Fintype.sum_prod_type, variation,
    ←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun E _ => ?_
  rw [risk,mean,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [reject,←mul_assoc]
  change _ * (if word E w ∈ T then 1 else 0) ≤
    (if word E w ∈ T then mass p (word E w) else 0) +
      |mass p (word E w) - Bind.outside p n E * product (fun i => inside p (E i)) w|
  by_cases h : word E w ∈ T
  · rw [if_pos h,if_pos h,mul_one,←sub_le_iff_le_add',abs_sub_comm]
    exact le_abs_self _
  rw [if_neg h,if_neg h,mul_zero,zero_add]
  exact abs_nonneg _

theorem pick (hp : p.Positive) (low : cost (mass p) T ≤ 1/8)
    (diff : variation p n r k ≤ 1/16) (enough : Redraw.shortage p D η m n r k ≤ 1/16) :
    ∃ E : Fin (k+1) → Edge A r,
      m ≤ (Redraw.available p D η n E).card ∧ risk p T E ≤ 1/4 := by
  let f := fun E : Fin (k+1) → Edge A r =>
    if (Redraw.available p D η n E).card < m then (1:ℝ) else 0
  obtain ⟨E,le⟩ := (outside_law p hp n r k).choose (fun E => risk p T E + f E)
  unfold mean at le
  simp only [mul_add,Finset.sum_add_distrib] at le
  have tight : risk p T E + f E ≤ 1/4 := by
    refine le.trans (le_trans (add_le_add (risk_le p T) enough) ?_)
    linarith only [low,diff]
  have nn : 0 ≤ risk p T E := (product_law (fun i => inside_law p hp n (E i))).mean_nn
    (fun _ => by unfold reject;split <;> norm_num)
  unfold f at tight
  split at tight
  next => linarith only [tight,nn]
  next no => exact ⟨E,le_of_not_gt no,by simpa only [add_zero] using tight⟩

end Offer
end CutOverlaps.Dictionary.MetricCode
end

/-! From a stationary source to one explicit product of good factors
and fixed intervening words, after deletion of any small set of long words. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Offer
open Forecast LocalRatio Bind
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] (p : Process A) {m n a b r k : ℕ} {u : Word A m} {v : Word A n} {D η ε τ : ℝ}
    {P : (Word A n → ℝ) → Prop}

def selectable (τ : ℝ) (l k r : ℕ) :=
  ∀ (n : ℕ) (P : (Word A n → ℝ) → Prop), rich (mass p) τ P →
    ∀ T : Set (Word A (size (pad n r) (k+1))), cost (mass p) T ≤ 1/8 →
      ∃ (E : Fin (k+1) → Edge A r) (q : Fin (k+1) → Word A n → ℝ) (V : Finset (Fin (k+1))),
        (∀ i, law (q i)) ∧ settled P q Finset.univ V ∧ l ≤ V.card ∧
        mean (product q) (reject T E) ≤ 1/2

theorem plan (hp : p.Positive) (pt : 0 < τ) (small : τ ≤ 1) (l : ℕ) :
    ∀ᶠ k in atTop, ∀ᶠ r in atTop, selectable p τ l k r := by
  obtain ⟨D,big,avail⟩ := Redraw.schedule p hp (half_pos pt)
  have pd := zero_lt_one.trans_le big
  have hs : τ/2/D ≤ 1 := (div_le_one pd).mpr ((half_le_self pt.le).trans (small.trans big))
  obtain ⟨m,enough⟩ := budget (div_pos (half_pos pt) pd) hs l
  filter_upwards [avail m (1/16) (by norm_num)] with k size
  filter_upwards [size] with r all
  intro n P yes T low
  obtain ⟨E,many,cheap⟩ := pick p hp low (all n).1 (all n).2
  have offer : rich (mass p) (τ/2+τ/2) P := by rwa [add_halves]
  refine ⟨E,enough_slots (q := fun i => inside p (E i)) (G := reject T E)
    (fun i => inside_law p hp n (E i)) hs
    (fun _ hi => inherit_rich p offer big hi) ?_ cheap (enough _ many)⟩
  intro w
  unfold reject
  split <;> norm_num

end Offer
end CutOverlaps.Dictionary.MetricCode
end
