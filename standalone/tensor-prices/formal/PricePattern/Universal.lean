module

public import PricePattern.Design

/-! The histogram pattern has the full rate under the ordinary spectral laws. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace Pattern

variable {k C ι L : Type*} [Fintype C] [DecidableEq C] [Field k]
  [Fintype ι] [DecidableEq L]


/-- For a tiny format of length r with log price p, repeat and pad
inside one block, then take powers over all blocks. No rate or
optimizer is assumed for the best block of a growing length. -/
def Witness (C : Type*) [Fintype C] {k : Type*}
    (N : ∀ n, ((Index C n → Word C n) → k) → ℝ) [Field k]
    (r : ℕ) (p : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∃ f : Word C n → k,
    exp ((copies (Fintype.card C) n : ℝ) * ((block (Fintype.card C) n / r : ℕ) * p))
      ≤ N n (fun x => ∏ i, f (x i))

theorem witness_lower {m r : ℕ} (hm : 1 < m) (hr : 0 < r) {p w : ℝ} (hw : w < p / r)
    {y : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, (copies m n : ℝ) * (((block m n / r : ℕ) : ℝ) * p)
        ≤ y n + addr m n * log m) :
    ∀ᶠ n in atTop, w < y n / n := by
  have ht := (((payload_rate hm).mul ((repeat_rate hr).comp
    (block_grows hm))).mul_const (p / r)).sub ((addr_rate hm).mul_const (log m))
  rw [one_mul,one_mul,zero_mul,sub_zero] at ht
  filter_upwards [ht.eventually_const_lt hw,hb,eventually_gt_atTop 0,
    (block_grows hm).eventually (eventually_gt_atTop 0)] with n he h hn hd
  apply he.trans_le
  have hn' : (0:ℝ) < n := by positivity
  have hd' : (block m n : ℝ) ≠ 0 := by positivity
  change (copies m n : ℝ) * block m n / n *
    (((block m n / r : ℕ) : ℝ) * r / block m n) * (p / r) -
    addr m n / (n : ℝ) * log m ≤ _
  apply le_trans _ (div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr h) hn'.le)
  exact le_of_eq (by field_simp)

/-- One field-independent address book and any pair of distinct
values. Only actual coordinate slices, finite linear operations,
and fixed test prices repeated inside the available storage are needed. -/
theorem universal (hm : 1 < Fintype.card C)
    (letter : ι → C → L) (sep : Function.Injective fun c i => letter i c)
    (book : ∀ n, AddressBook C n) {u v : k} (ne : u ≠ v)
    {N : ∀ n, ((Index C n → Word C n) → k) → ℝ} (hf : ∀ n, Fold (N n))
    {y : ℕ → ℝ} {V : ℝ}
    (hp : ∀ᶠ n in atTop, ∀ a, N n (slice (reads letter n) a (bits (book n) u v)) ≤ exp (y n))
    (up : ∀ᶠ n in atTop, y n ≤ n * V)
    (ht : ∀ w < V, ∃ r : ℕ, 0 < r ∧ ∃ p : ℝ, w < p / r ∧ Witness C N r p) :
    Tendsto (fun n => y n / n) atTop (𝓝 V) := by
  apply tendsto_order.mpr
  constructor
  · intro w hw
    obtain ⟨r,hr,p,hp',he⟩ := ht w hw
    apply witness_lower hm hr hp'
    filter_upwards [hp,he] with n hn hx
    obtain ⟨f,hf'⟩ := hx
    exact exponential_bound hm
      (hf'.trans (fold_bits hm letter sep (book n) ne (hf n) hn f))
  · intro w hw
    filter_upwards [up,eventually_gt_atTop 0] with n h hn
    exact lt_of_le_of_lt ((div_le_iff₀' (by positivity : (0:ℝ)<n)).mpr h) hw


end Pattern
end PhasePrices
