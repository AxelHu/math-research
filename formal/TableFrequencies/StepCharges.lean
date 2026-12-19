import TableFrequencies.Orthants

/-! Integer comparison at two consecutive totals. The binary base is
kept fixed in the first three entries. The local grid is the 729 shifts
already used for the single-total problem. -/

namespace TableFrequencies.Steps
open TableFrequencies.Grid

def S : ℤ := 3000000000000000000000000
def B : ℤ := 2000000000000000000000001
def A : ℤ := 1990257613609791765733082
def D : ℤ := 2361378316344351446265699

def shift (h : ℤ) (v : Point) : Point :=
  ⟨-9101869462570653042887969*v.x + S*v.y,
   -A*v.x - 7301493916707529924362616*v.y + S*v.z,
   -D*v.x - 6734194670592733164842827*v.y - 10577614682914138079965856*v.z + S*h⟩

def weight (v : Point) : ℤ := 2*v.x+v.y+v.z

def bill (t d : ℤ) : ℤ := max 0 ((d-t+(B-1))/B)

def score (h : ℤ) (u v : Point) : ℤ :=
  let r := shift h v
  weight v + bill u.x r.x + bill u.y r.y + bill u.z r.z

def initial (u : Point) : ℤ := bill u.x 0 + bill u.y 0 + bill u.z 0

theorem score_origin (u : Point) : score 0 u origin = initial u := by
  simp [score,origin,initial,weight,shift]

theorem bill_nonneg (t d : ℤ) : 0 ≤ bill t d := le_max_left _ _

theorem bill_le {t d k : ℤ} (hk : 0 ≤ k) : bill t d ≤ k ↔ d-B*k ≤ t := by
  unfold bill B
  rw [max_le_iff]
  omega

theorem bill_zero {t : ℤ} : bill t 0 = 0 ↔ 0 ≤ t := by
  have h := bill_le (t := t) (d := 0) (k := 0) le_rfl
  have hn := bill_nonneg t 0
  rw [mul_zero,sub_zero] at h
  omega

theorem bill_anti {u t : ℤ} (h : u ≤ t) (d : ℤ) : bill t d ≤ bill u d := by
  have hu := bill_nonneg u d
  exact (bill_le hu).mpr (((bill_le hu).mp le_rfl).trans h)

theorem bill_difference (u t : ℤ) :
    bill u t ≤ bill u (t+S) ∧ bill u (t+S) ≤ bill u t + 2 := by
  have h := bill_nonneg u t
  have h' := bill_nonneg u (t+S)
  have h₁ := (bill_le h).mp le_rfl
  have h₂ := (bill_le h').mp le_rfl
  rw [bill_le h',bill_le (show 0 ≤ bill u t+2 by omega)]
  rw [mul_add]
  have hb : S ≤ 2*B := by decide
  have hs : 0 ≤ S := by decide
  omega

theorem bill_save {d : ℤ} (hd : d ≤ -2*B) (u : ℤ) :
    bill u d ≤ max 0 (bill u 0-2) := by
  have h := bill_nonneg u 0
  have he := (bill_le h).mp le_rfl
  rw [bill_le (le_max_left _ _)]
  have hle := mul_le_mul_of_nonneg_left (le_max_right (0 : ℤ) (bill u 0-2))
    (show 0 ≤ B by decide)
  rw [mul_sub] at hle
  omega

theorem score_anti {u t : Point} (h : Below u t) (m : ℤ) (v : Point) :
    score m t v ≤ score m u v := by
  have hx := bill_anti h.1 (shift m v).x
  have hy := bill_anti h.2.1 (shift m v).y
  have hz := bill_anti h.2.2 (shift m v).z
  simp only [score]
  omega

theorem step_bound (u v : Point) :
    score 0 u v ≤ score 1 u v ∧ score 1 u v ≤ score 0 u v+2 := by
  have h := bill_difference u.z (shift 0 v).z
  simp only [score,shift,mul_zero,mul_one,add_zero] at h ⊢
  omega

def e₁ : Point := ⟨1,0,0⟩
def e₂ : Point := ⟨0,1,0⟩
def e₃ : Point := ⟨0,0,1⟩
def e₁₂ : Point := ⟨1,1,0⟩

def Test (u v : Point) := initial u + 2 ≤ score 1 u v

def Five (u : Point) :=
  Test u origin ∧ Test u e₁ ∧ Test u e₂ ∧ Test u e₃ ∧ Test u e₁₂

def Drop (u : Point) := ∀ v, Small v → Test u v

theorem Drop.five {u : Point} (h : Drop u) : Five u :=
  ⟨h _ (by decide),h _ (by decide),h _ (by decide),h _ (by decide),h _ (by decide)⟩

theorem Drop.anchor {u : Point} (h : Drop u) :
    (∀ v, Small v → initial u ≤ score 0 u v) ∧ score 1 u origin = initial u+2 := by
  constructor
  · intro v hv
    have h₁ := h v hv
    unfold Test at h₁
    have h₂ := step_bound u v
    omega
  · exact le_antisymm ((step_bound u origin).2.trans_eq (by rw [score_origin])) h.five.1

theorem Five.budget {u : Point} (h : Five u) : 0 ≤ initial u ∧ initial u ≤ 1 := by
  have hx := bill_save (d := (shift 1 e₁₂).x) (by decide) u.x
  have hy := bill_save (d := (shift 1 e₁₂).y) (by decide) u.y
  have hz := bill_save (d := (shift 1 e₁₂).z) (by decide) u.z
  have nx := bill_nonneg u.x 0
  have ny := bill_nonneg u.y 0
  have nz := bill_nonneg u.z 0
  have hc := h.2.2.2.2
  simp only [Test,score,initial,show weight e₁₂ = 3 by decide] at hc ⊢
  omega

theorem Test.exclude {u v : Point} (h : Test u v)
    {i j k : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hbudget : weight v + i + j + k ≤ initial u + 1) :
    ¬ Below ⟨(shift 1 v).x-B*i,(shift 1 v).y-B*j,(shift 1 v).z-B*k⟩ u := by
  intro he
  have hx := (bill_le (d := (shift 1 v).x) hi).mpr he.1
  have hy := (bill_le (d := (shift 1 v).y) hj).mpr he.2.1
  have hz := (bill_le (d := (shift 1 v).z) hk).mpr he.2.2
  simp only [Test,score] at h
  omega

end TableFrequencies.Steps
