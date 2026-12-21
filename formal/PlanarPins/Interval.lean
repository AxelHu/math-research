import PlanarPins.Angular
import PlanarPins.Rounding

/-! A single interval out of each approximation is enough. Its original-law angular tail is explicit. -/

noncomputable section
open Set Filter SharpProfiles SpreadProjections PinnedProfiles PairedEntropy IrregularPins Real
open scoped Classical

namespace PlanarPins


structure Block (Ω F I A B C Z : Type*) [Fintype Ω] [Fintype F]
    [Fintype I] [Fintype A] [Fintype B] where
  P : Law Ω
  Q : Law Ω
  base : Ω → F
  prior : Ω → Z
  W : Ω → C
  X : ℕ → Ω → I
  Y : ℕ → Ω → A
  V : ℕ → Ω → B
  j : ℕ
  l : ℝ
  c : ℝ
  K : ℝ
  S : ℕ → Ω → Prop
  T : ℕ → Ω → Prop
  bad : ℕ → Ω → Prop
  width : 0 ≤ l
  overhead : 0 ≤ c
  density : Density Q P K
  known : ∀ k < j, Refines (V k) W
  seen : Refines prior (X j)
  cards : Row Q j 1 l c base X Y V S T bad
  initial : branching (bundle base W) (Y 0) c

namespace Block

variable {Ω F I A B C Z : Type*} [Fintype Ω] [Fintype F] [Fintype I]
    [Fintype A] [Fintype B] [Fintype C] (D : Block Ω F I A B C Z)

def spatialH (k : ℕ) := givenH D.Q D.prior (D.X k)
def loss := D.j*(2*D.c+2*log 2)+full 1 D.l D.c *
    (∑ i ∈ Finset.range D.j, omissions D.Q (D.S i) (D.T i) (D.bad i))

theorem paired :
    D.spatialH 0 - D.spatialH D.j + givenH D.Q (bundle D.base D.W) (D.Y D.j) ≤
      D.j*D.l+D.loss+D.c := by
  have he := segment D.Q D.cards D.W D.known D.width D.overhead
  have hr (i) (hi : i ≤ D.j) : Refines (D.X i) (D.X 0) := by
    induction i with
    | zero => exact self_ref _
    | succ i ih => exact (D.cards.spatial i hi).trans (ih (Nat.le_of_succ_le hi))
  have ht := givenH_cap D.Q D.overhead D.initial
  unfold spatialH
  rw [givenH_eq D.Q (D.seen.trans (hr _ le_rfl)),givenH_eq D.Q D.seen]
  unfold increase
  unfold increase rowCost toll at he
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,←Finset.mul_sum]
    at he
  unfold loss
  linarith only [he,ht]

structure AtInterval (f X : ℝ → ℝ) (a b N e : ℝ) : Prop where
  scale : 0 < N
  densityCost : D.K ≤ e*N
  short : D.c ≤ e*N
  time : D.j*D.l ≤ (b-a+e)*N
  raw : D.loss ≤ e*N
  late : (X (1-a)-e)*N ≤ D.spatialH 0
  early : D.spatialH D.j ≤ (X (1-b)+e)*N
  incoming : Tail D.P (fun _ => True) (exp D.K) (e*N)
    ((L f 1 a b-e)*N) (original D.P (bundle D.base D.W) (D.Y D.j))

theorem approx {f X : ℝ → ℝ} {a b N e : ℝ} (H : D.AtInterval f X a b N e) :
    X (1-a)-X (1-b)+L f 1 a b ≤ b-a+8*e := by
  have tr : Transfer D.Q D.P (fun _ => True) D.K (exp D.K) :=
    ⟨D.density.ac _ _,fun _ _ => trivial,D.density.cost _ _,
      (exp_pos _).le,D.density.mass _ _⟩
  have hw := tr.read _ _ H.incoming (fun _ _ _ => le_rfl)
  apply le_of_mul_le_mul_right _ H.scale
  linarith only [D.paired,hw,H.late,H.early,H.time,H.raw,H.densityCost,H.short]

end Block

end PlanarPins
