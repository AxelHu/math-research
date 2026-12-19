import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.List.Basic

/-! A finite verification rule for the integer orthant computation.
All comparisons use the scale 30,000,000 and spacing 20,000,001.
There is no floating point computation in this module. -/

namespace TableFrequencies.Grid

structure Point where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq, Repr

def origin : Point := ⟨0, 0, 0⟩

def top : Point := ⟨3000000000, 3000000000, 3000000000⟩

def Below (a b : Point) : Prop := a.x ≤ b.x ∧ a.y ≤ b.y ∧ a.z ≤ b.z

instance (a b : Point) : Decidable (Below a b) := by
  unfold Below
  infer_instance

theorem Below.trans {a b c : Point} (h : Below a b) (k : Below b c) : Below a c :=
  ⟨h.1.trans k.1, h.2.1.trans k.2.1, h.2.2.trans k.2.2⟩

def Small (v : Point) : Prop :=
  -4 ≤ v.x ∧ v.x ≤ 4 ∧ -4 ≤ v.y ∧ v.y ≤ 4 ∧ -4 ≤ v.z ∧ v.z ≤ 4

instance (v : Point) : Decidable (Small v) := by
  unfold Small
  infer_instance

def row (v : Point) : Point :=
  ⟨-91018695*v.x + 30000000*v.y,
   -19902576*v.x - 73014939*v.y + 30000000*v.z,
   -23613783*v.x - 67341948*v.y - 105776148*v.z⟩

def pay (u d : ℤ) := max 0 ((d-u+20000000)/20000001)

def cost (u v : Point) : ℤ :=
  let d := row v
  2*v.x + v.y + v.z + pay u.x d.x + pay u.y d.y + pay u.z d.z

theorem pay_antitone {u v : ℤ} (h : u ≤ v) (d : ℤ) : pay v d ≤ pay u d := by
  unfold pay
  exact max_le_max le_rfl (by omega)

theorem cost_antitone {u t : Point} (h : Below u t) (v : Point) :
    cost t v ≤ cost u v := by
  have hx := pay_antitone h.1 (row v).x
  have hy := pay_antitone h.2.1 (row v).y
  have hz := pay_antitone h.2.2 (row v).z
  simp only [cost]
  omega

def axis : List ℤ := [-4,-3,-2,-1,0,1,2,3,4]

def shifts : List Point :=
  axis.flatMap fun x => axis.flatMap fun y => axis.map fun z => ⟨x,y,z⟩

theorem mem_axis (x : ℤ) : x ∈ axis ↔ -4 ≤ x ∧ x ≤ 4 := by
  simp [axis]
  omega

theorem mem_shifts (v : Point) : v ∈ shifts ↔ Small v := by
  rcases v with ⟨x,y,z⟩
  simp [shifts, List.mem_flatMap, List.mem_map, mem_axis, Small, and_assoc]

def census (j : ℤ) (u : Point) (vs : List Point) :=
  (vs.filter fun v => decide (cost u v ≤ j)).length

theorem census_mono {u t : Point} (h : Below u t) (j : ℤ) (vs : List Point) :
    census j u vs ≤ census j t vs := by
  induction vs with
  | nil => exact le_rfl
  | cons v vs ih =>
    unfold census at *
    by_cases hu : cost u v ≤ j
    · have ht := (cost_antitone h v).trans hu
      simpa [hu, ht] using ih
    · by_cases ht : cost t v ≤ j
      · simpa [hu, ht] using Nat.le_succ_of_le ih
      · simpa [hu, ht] using ih

def Valid (j : ℤ) (u : Point) : Prop :=
  cost u origin = j ∧ ∀ v, Small v → j ≤ cost u v

def Holds (us : List Point) (u : Point) : Prop := ∃ t ∈ us, Below u t

/-- A clipped corner is either redundant or too small even for the anchor. -/
def accepts (j : ℤ) (us : List Point) (t : Point) : Bool :=
  decide (j < cost t origin) || us.any fun v => decide (Below t v)

theorem accepts_sound {j : ℤ} {u t : Point} {us : List Point}
    (h : Valid j u) (ht : Below u t) (ha : accepts j us t = true) : Holds us u := by
  simp only [accepts, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at ha
  rcases ha with ha | ⟨v, hv, htv⟩
  · exact False.elim ((not_lt_of_ge ((cost_antitone ht origin).trans h.1.le)) ha)
  · exact ⟨v,hv,ht.trans htv⟩

structure Cut where
  threshold : Point
  shift : Point
  next : List Point

def covered (j : ℤ) (b : Point) (us : List Point) (t : Point) : Bool :=
  accepts j us t ||
    (accepts j us ⟨b.x-1,t.y,t.z⟩ && accepts j us ⟨t.x,b.y-1,t.z⟩ &&
      accepts j us ⟨t.x,t.y,b.z-1⟩)

def safe (j : ℤ) (front : List Point) (s : Cut) : Bool :=
  decide (Small s.shift) && decide (cost s.threshold s.shift < j) &&
    front.all (covered j s.threshold s.next)

theorem advance {j : ℤ} {front : List Point} {s : Cut} {u : Point}
    (h : Valid j u) (hf : Holds front u) (hs : safe j front s = true) : Holds s.next u := by
  obtain ⟨t, ht, hut⟩ := hf
  simp only [safe, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  have hn : ¬ Below s.threshold u :=
    fun hle => (not_lt_of_ge (h.2 _ hs.1.1)) ((cost_antitone hle _).trans_lt hs.1.2)
  have hc := hs.2 t ht
  simp only [covered, Bool.or_eq_true, Bool.and_eq_true] at hc
  rcases hc with hc | ⟨⟨h₁,h₂⟩,h₃⟩
  · exact accepts_sound h hut hc
  by_cases hx : s.threshold.x ≤ u.x
  · by_cases hy : s.threshold.y ≤ u.y
    · have hz : ¬ s.threshold.z ≤ u.z := fun hz => hn ⟨hx,hy,hz⟩
      refine accepts_sound h ?_ h₃
      exact ⟨hut.1,hut.2.1,by dsimp; omega⟩
    · refine accepts_sound h ?_ h₂
      exact ⟨hut.1,by dsimp; omega,hut.2.2⟩
  · refine accepts_sound h ?_ h₁
    exact ⟨by dsimp; omega,hut.2.1,hut.2.2⟩

/-- A single coordinatewise upper bound on the final corners gives a short
list of shifts. The list itself is checked against all 729 shifts. -/
def screen (j : ℤ) (b : Point) := shifts.filter fun v => decide (cost b v ≤ j)

theorem screen_exact {j : ℤ} {b t : Point} (h : Below t b) :
    census j t shifts = census j t (screen j b) := by
  unfold census screen
  rw [List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro v _
  by_cases hv : cost t v ≤ j
  · simp [hv, (cost_antitone h v).trans hv]
  · simp [hv]

structure Envelope where
  bound : Point
  domain : List Point

def verified (j : ℤ) (e : Envelope) (front : List Point) : List Cut → Bool
  | [] => front.all fun t =>
      decide (j ≤ 3) && decide (Below t e.bound) && decide (census j t e.domain ≤ 7)
  | s::rs => safe j front s && verified j e s.next rs

theorem sound {j : ℤ} {u : Point} (h : Valid j u) {front : List Point}
    (hf : Holds front u) {cert : List Cut} {e : Envelope}
    (he : e.domain = screen j e.bound) (hc : verified j e front cert = true) :
    j ≤ 3 ∧ census j u shifts ≤ 7 := by
  induction cert generalizing front with
  | nil =>
    obtain ⟨t,ht,hu⟩ := hf
    simp only [verified, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hj,hb⟩,hn⟩ := hc t ht
    rw [he, ← screen_exact hb] at hn
    exact ⟨hj, (census_mono hu j shifts).trans hn⟩
  | cons s rs ih =>
    rw [verified,Bool.and_eq_true] at hc
    exact ih (advance h hf hc.1) hc.2

theorem certified {j : ℤ} {u : Point} (h : Valid j u) (hu : Below u top)
    {cert : List Cut} {e : Envelope}
    (hc : (decide (e.domain = screen j e.bound) && verified j e [top] cert) = true) :
    j ≤ 3 ∧ census j u shifts ≤ 7 := by
  rw [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact sound h ⟨top, List.mem_singleton_self _, hu⟩ hc.1 hc.2

end TableFrequencies.Grid
