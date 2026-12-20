import ChainOptima.Obstruction.FourWitness

/-! Nonnegative bases for the ambient four-dimensional real span and
its three-dimensional section. -/

noncomputable section
namespace ChainOptima.Obstruction.Four

open SharpChain SharpChain.Sample MeasureTheory Node

theorem good₀ : Good 1 0 0 0 := by simpa using side_good le_rfl

theorem good₁ : Good 0 0 1 0 := by
  apply Good.of_probes le_rfl le_rfl zero_le_one le_rfl <;> intro n <;> simp [probe]

theorem good₂ : Good 0 0 1 1 := by
  apply Good.of_probes le_rfl le_rfl zero_le_one zero_le_one
  · intro n
    unfold probe
    linarith only [sq_nonneg (r n)]
  intro n
  unfold probe
  linarith only [r_half n]

theorem good₃ : Good 0 1 1 0 := by
  apply Good.of_probes le_rfl zero_le_one zero_le_one le_rfl
  · intro n
    unfold probe
    linarith only [r_half n]
  intro n
  simp [probe]

def full : Fin 4 → Measure Node := ![law 1 0 0 0,law 0 0 1 0,law 0 0 1 1,law 0 1 1 0]
def slice (i : Fin 3) := full i.castSucc

instance full_finite (i : Fin 4) : IsFiniteMeasure (full i) := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl|rfl|rfl|rfl
  · exact good₀.finite
  · exact good₁.finite
  · exact good₂.finite
  · exact good₃.finite

instance slice_finite (i : Fin 3) : IsFiniteMeasure (slice i) := full_finite _

def expansion (p : Fin 4 → ℝ) (x : Node) := ∑ i, p i * atom (full i) x
def restricted (p : Fin 3 → ℝ) (x : Node) := ∑ i, p i * atom (slice i) x

theorem expansion_eq (p : Fin 4 → ℝ) (x : Node) :
    expansion p x = w (p 0) (p 3) (p 1+p 2+p 3) (p 2) x := by
  rw [expansion,Fin.sum_univ_four]
  change p 0 * atom (law 1 0 0 0) x + p 1 * atom (law 0 0 1 0) x +
    p 2 * atom (law 0 0 1 1) x + p 3 * atom (law 0 1 1 0) x = _
  rw [good₀.models x,good₁.models x,good₂.models x,good₃.models x]
  cases x with
  | root => simp [w]
  | spine n => cases n <;> simp [w]
  | leaf n => cases n <;> simp [w] <;> ring
  | test n =>
    cases n with
    | zero => simp [w]; ring
    | succ n => simp only [w]; split <;> unfold probe <;> ring

theorem restricted_eq (p : Fin 3 → ℝ) (x : Node) :
    restricted p x = w (p 0) 0 (p 1+p 2) (p 2) x := by
  let P : Fin 4 → ℝ := ![p 0,p 1,p 2,0]
  have hh : restricted p x = expansion P x := by
    rw [restricted,expansion,Fin.sum_univ_three,Fin.sum_univ_four,show P 3=0 by rfl,
      zero_mul,add_zero]
    rfl
  rw [hh,expansion_eq]
  change w (p 0) 0 (p 1+p 2+0) (p 2) x = _
  rw [add_zero]

theorem full_independent : Function.Injective expansion := by
  intro p q he
  have hh (x : Node) := congrFun he x
  have h0 := hh root
  have h1 := hh (leaf 0)
  have h2 := hh (spine 1)
  have h3 := hh (test 0)
  simp only [expansion_eq,w,show r 0 = 1/2 by norm_num [r]] at h0 h1 h2 h3
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl|rfl|rfl|rfl <;> linarith only [h0,h1,h2,h3]

theorem slice_independent : Function.Injective restricted := by
  intro p q he
  have hh (x : Node) := congrFun he x
  have h0 := hh root
  have h1 := hh (leaf 0)
  have h2 := hh (spine 1)
  simp only [restricted_eq,w,show r 0 = 1/2 by norm_num [r]] at h0 h1 h2
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl|rfl|rfl <;> linarith only [h0,h1,h2]

theorem full_iff (μ : Measure Node) :
    InAtomSpan full μ ↔ ∃ a b c d, Models μ a b c d := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨p 0,p 3,p 1+p 2+p 3,p 2,fun x => (hp x).trans (expansion_eq p x)⟩
  rintro ⟨a,b,c,d,h⟩
  let p : Fin 4 → ℝ := ![a,c-d-b,d,b]
  refine ⟨p,fun x => (h x).trans ?_⟩
  change w a b c d x = expansion p x
  rw [expansion_eq]
  change w a b c d x = w a b (c-d-b+d+b) d x
  rw [show c-d-b+d+b=c by ring]

theorem slice_iff (μ : Measure Node) :
    InAtomSpan slice μ ↔ ∃ a c d, Models μ a 0 c d := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨p 0,p 1+p 2,p 2,fun x => (hp x).trans (restricted_eq p x)⟩
  rintro ⟨a,c,d,h⟩
  let p : Fin 3 → ℝ := ![a,c-d,d]
  refine ⟨p,fun x => (h x).trans ?_⟩
  change w a 0 c d x = restricted p x
  rw [restricted_eq]
  change w a 0 c d x = w a 0 (c-d+d) d x
  rw [sub_add_cancel]

end ChainOptima.Obstruction.Four
