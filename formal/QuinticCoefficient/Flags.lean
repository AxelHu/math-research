import QuinticCoefficient.Orders
import QuinticCoefficient.Divisors

/-! Finite obstructions. The geometric inputs to the flags are leading
orders *after* moving the point to C. Constructors do not refer to a
valuation ring. They specify only the data needed for summation. -/
namespace QuinticCoefficient

/-- n is signed, C sums the four coordinate orders, B is the β order. -/
inductive FullFlag (n C B : ℤ) : Prop
  | outside (hn : n ≤ 0) (hc : 0 ≤ C) (hb : 0 ≤ B)
  | pair (hc : 2*n ≤ C) (hb : 0 ≤ B)
  | singleOrLow (hc : n ≤ C) (hb : n ≤ B)
  | high (s v f : ℤ) (hn : 0 < n) (hs : 0 < s) (hv : 0 ≤ v) (hf : 0 ≤ f)
      (cap : n ≤ 24*s+4*v+2*f) (beta : min (16*s+6*v) n ≤ B)
      (hc : min (16*s+2*f) n + min (16*s+2*f+6*v) n ≤ C)

theorem full_place {n C B : ℤ} (h : FullFlag n C B) : 2*n-C ≤ B := by
  cases h with
  | high s v f hn hs hv hf cap beta hc =>
    have h' := high_full s v f n B _ _ hn hs hv hf cap beta le_rfl le_rfl
    omega
  | _ => omega

/-- C now sums the three non-missing coordinate orders, Y is the order
in the missing position of Y, b is the base order of its contraction. -/
inductive MissingFlag (n f C Y b : ℤ) : Prop
  | outside (hn : n+f ≤ 0) (hc : 0 ≤ C)
  | pair (hc : n+f ≤ C)
  | single (hf : f = 0) (hn : n ≤ 4*Y) (hc : 0 ≤ C)
  | early (s v H : ℤ) (hf : f = 0) (hn : 0 < n)
      (hs : 0 < s) (hv : 0 ≤ v) (nt : min (s+v) H ≤ Y)
      (h₁ : n ≤ H) (h₂ : H ≤ 6*s+v) (hc : min (16*s) n ≤ C)
  | late (s v : ℤ) (hf : f = 0) (hs : 0 < s)
      (hv : 0 < v) (ht : Y=s+v) (cap : n ≤ 24*s+4*v)
      (le : n ≤ 16*s+6*v) (cut : v ≤ b) (hc : min (16*s) n ≤ C)

theorem missing_place {n f C Y b : ℤ} (h : MissingFlag n f C Y b)
    (hy : 0 ≤ Y) (hb : 0 ≤ b) : n+f-C ≤ 4*Y+b := by
  cases h with
  | early s v H hf hn hs hv nt h₁ h₂ hc =>
    have := low n s Y v 0 H hs le_rfl hv hn nt (by omega) (by omega)
    omega
  | late s v hf hs hv ht cap le cut hc =>
    have := high_missing s v n b C hs hv cap le cut hc
    omega
  | _ => omega

variable {I : Type*} [Fintype I]

/-- Alternative outcomes for a hypothetical failing comparison.
The sums in either case take place over any common finite support. -/
def FlagData (m H m₀ : ℤ) (I : Type*) [Fintype I] : Prop :=
  ∃ (d y g a c : ℤ) (n J k κ C : I → ℤ), m₀ = 4*d ∧ 0 < a ∧
    H = 5*d-4*y-g ∧ c = 2*d-4*y-2*a-∑ i, k i ∧
    (∑ i, J i = 2*H-4*d-2*a) ∧ (∑ i, κ i = m-m₀) ∧
    (∀ i, n i = J i-2*k i-κ i) ∧
    ((∃ B : I → ℤ, (∑ i, B i = H-4*d+16*y) ∧ (∑ i, C i = 4*c) ∧
      ∀ i, FullFlag (n i) (C i) (B i)) ∨
    (∃ f Y b : I → ℤ, (∑ i, f i = g) ∧ (∑ i, C i = 3*c) ∧ (∑ i, Y i = y) ∧
      (∑ i, b i = d-c) ∧
      ∀ i, MissingFlag (n i) (f i) (C i) (Y i) (b i) ∧ 0 ≤ Y i ∧ 0 ≤ b i))

theorem certificate {h H m m₀ : ℤ}
    (nonneg : 0 ≤ m₀) (loss : m₀ ≤ m) (wr : 2*h ≤ 3*m)
    (data : h < 2*H → m+m₀ < 2*H → m ≤ H+1 → FlagData m H m₀ I) :
    H ≤ m ∧ (m=H → m₀=m) ∧ (m=H+1 → 4 ≤ H → H-1 ≤ m₀) := by
  apply comparison h H m m₀ nonneg loss wr
  intro hh hm h₁
  obtain ⟨d,y,g,a,c,n,J,k,κ,C,hm₀,ha,hd,cs,hj,hκ,hn,cases⟩ := data hh hm h₁
  have sn := total n J k κ hd cs hj hκ hn
  rcases cases with ⟨B,sb,sc,localB⟩ | ⟨f,Y,b,sf,sc,sy,sb,localY⟩
  · left
    exact (full (m:=m) n C B ha hd (by omega)
      (fun i => full_place (localB i)) sn sc sb).2
  · right
    exact (missing (m:=m) n f C Y b ha hd (by omega)
      (fun i => missing_place (localY i).1 (localY i).2.1 (localY i).2.2) sn sf sc sy sb).2

end QuinticCoefficient
