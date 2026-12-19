import CoordinateLaws.RoundingBudget

/-! A direct covering argument with fourteen linear branches.
For every fractional point it constructs a binary offset whose linear
cost plus the three allowed penalties is at most 2p+q+r+1.849.
All constants are rational. There is no subdivision or numerical oracle. -/

noncomputable section

namespace CoordinateLaws.Optimal.Rounding

def first (x y : ℝ) : ℝ := (-30339565*x + 10000000*y) / 10000000

def second (x y z : ℝ) : ℝ := (-6634192*x - 24338313*y + 10000000*z) / 10000000

def third (x y z : ℝ) : ℝ := (-7871261*x - 22447316*y - 35258716*z) / 10000000

def Binary (a b c : ℤ) : Prop :=
  0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1

def Admits (x y z : ℝ) (i j k : ℕ) : Prop :=
  first x y ≤ 999/1000 + 2 * (i : ℝ)/3 ∧
  second x y z ≤ 999/1000 + 2 * (j : ℝ)/3 ∧
  third x y z ≤ 999/1000 + 2 * (k : ℝ)/3

def Ticket (p q r B : ℝ) : Prop :=
  ∃ (a b c : ℤ) (i j k : ℕ), Binary a b c ∧
    2*(a : ℝ) + b + c + i + j + k ≤ B ∧
    Admits (a-p) (b-q) (c-r) i j k

variable {p q r : ℝ}

theorem low_strip (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hs : 2*p + q + r ≤ 151/1000) : Ticket p q r 1 := by
  refine ⟨0,0,0,0,0,0,by norm_num [Binary],by norm_num,?_⟩
  norm_num [Admits,first,second,third]
  constructor
  · linarith
  constructor <;> linarith

set_option maxHeartbeats 1200000 in
theorem second_strip (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hq' : q ≤ 1) (hr' : r ≤ 1)
    (hs : 2*p + q + r ≤ 1151/1000) : Ticket p q r 2 := by
  rcases le_or_gt (first (-p) (-q)) (-1/1000) with h₁ | h₁
  · refine ⟨0,1,0,0,0,1,by norm_num [Binary],by norm_num,?_⟩
    norm_num [Admits,first,second,third] at *
    constructor
    · linarith
    constructor <;> linarith
  rcases le_or_gt (second (-p) (-q) (-r)) (-1/1000) with h₂ | h₂
  · refine ⟨0,0,1,1,0,0,by norm_num [Binary],by norm_num,?_⟩
    norm_num [Admits,first,second,third] at *
    constructor
    · linarith
    constructor <;> linarith
  rcases le_or_gt (first (-p) (-q)) (2/3 - 1/1000) with h₃ | h₃
  · refine ⟨0,1,0,1,0,0,by norm_num [Binary],by norm_num,?_⟩
    norm_num [Admits,first,second,third] at *
    constructor
    · linarith
    constructor <;> linarith
  rcases le_or_gt (third (-p) (-q) (-r)) (17861261/10000000) with h₄ | h₄
  · refine ⟨1,0,0,0,0,0,by norm_num [Binary],by norm_num,?_⟩
    norm_num [Admits,first,second,third] at *
    constructor
    · linarith
    constructor <;> linarith
  refine ⟨0,0,0,0,0,2,by norm_num [Binary],by norm_num,?_⟩
  norm_num [Admits,first,second,third] at *
  constructor
  · linarith
  constructor <;> linarith

set_option maxHeartbeats 1200000 in
theorem third_strip (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 2*p + q + r ≤ 2151/1000) :
    Ticket p q r 3 := by
  rcases le_or_gt (first (-p) (-q)) (30329565/10000000) with h₁ | h₁
  · rcases le_or_gt (second (-p) (-q) (-r)) (6624192/10000000) with h₂ | h₂
    · refine ⟨1,0,1,0,0,0,by norm_num [Binary],by norm_num,?_⟩
      norm_num [Admits,first,second,third] at *
      constructor
      · linarith
      constructor <;> linarith
    rcases le_or_gt (third (-p) (-q) (-r)) (40308577/10000000) with h₃ | h₃
    · refine ⟨1,1,0,0,0,0,by norm_num [Binary],by norm_num,?_⟩
      norm_num [Admits,first,second,third] at *
      constructor
      · linarith
      constructor <;> linarith
    rcases le_or_gt (first (-p) (-q)) (2/3 - 1/1000) with h₄ | h₄
    · refine ⟨0,1,1,1,0,0,by norm_num [Binary],by norm_num,?_⟩
      norm_num [Admits,first,second,third] at *
      constructor
      · linarith
      constructor <;> linarith
    refine ⟨0,0,1,0,2,0,by norm_num [Binary],by norm_num,?_⟩
    norm_num [Admits,first,second,third] at *
    constructor
    · linarith
    constructor <;> linarith
  refine ⟨1,0,0,0,0,1,by norm_num [Binary],by norm_num,?_⟩
  norm_num [Admits,first,second,third] at *
  constructor
  · linarith
  constructor <;> linarith

set_option maxHeartbeats 900000 in
theorem high_strip (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) : Ticket p q r 4 := by
  rcases le_or_gt (first (-p) (-q)) (30329565/10000000) with h₁ | h₁
  · rcases le_or_gt (second (-p) (-q) (-r)) (30962505/10000000) with h₂ | h₂
    · refine ⟨1,1,1,0,0,0,by norm_num [Binary],by norm_num,?_⟩
      norm_num [Admits,first,second,third] at *
      constructor
      · linarith
      constructor <;> linarith
    refine ⟨1,1,0,0,0,1,by norm_num [Binary],by norm_num,?_⟩
    norm_num [Admits,first,second,third] at *
    constructor
    · linarith
    constructor <;> linarith
  refine ⟨1,0,1,0,1,0,by norm_num [Binary],by norm_num,?_⟩
  norm_num [Admits,first,second,third] at *
  constructor
  · linarith
  constructor <;> linarith

theorem Ticket.mono {A B : ℝ} (h : Ticket p q r A) (hAB : A ≤ B) : Ticket p q r B := by
  obtain ⟨a,b,c,i,j,k,hb,hc,hd⟩ := h
  exact ⟨a,b,c,i,j,k,hb,hc.trans hAB,hd⟩

theorem binary_lower (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : Ticket p q r (2*p + q + r + 1849/1000) := by
  rcases le_or_gt (2*p+q+r) (151/1000) with h₁ | h₁
  · exact (low_strip hp.1 hq.1 hr.1 h₁).mono (by linarith [hp.1,hq.1,hr.1])
  rcases le_or_gt (2*p+q+r) (1151/1000) with h₂ | h₂
  · exact (second_strip hp.1 hq.1 hr.1 hq.2 hr.2 h₂).mono (by linarith)
  rcases le_or_gt (2*p+q+r) (2151/1000) with h₃ | h₃
  · exact (third_strip hp.2 hq.1 hq.2 hr.1 hr.2 h₃).mono (by linarith)
  exact (high_strip hp.2 hq.1 hq.2 hr.1 hr.2).mono (by linarith)

end CoordinateLaws.Optimal.Rounding
