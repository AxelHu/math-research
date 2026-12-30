module

public import PricePattern.Limit

/-! From actual slices of one binary pattern to the asymptotic rate of every finite test. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace Pattern

variable {k C ι L : Type*} [Fintype C] [DecidableEq C] [Field k]

abbrev Word (C : Type*) [Fintype C] (n : ℕ) :=
  Fin (block (Fintype.card C) n) → C

abbrev Address (C : Type*) [Fintype C] (n : ℕ) :=
  Fin (addr (Fintype.card C) n) → C

abbrev Index (C : Type*) [Fintype C] (n : ℕ) :=
  Fin (copies (Fintype.card C) n)

abbrev Pad (C : Type*) [Fintype C] (n : ℕ) :=
  Fin (n - addr (Fintype.card C) n -
       copies (Fintype.card C) n * block (Fintype.card C) n) → C

abbrev AddressBook (C : Type*) [Fintype C] (n : ℕ) :=
  Option (Hist (Word C n) (Fintype.card (Index C n))) ↪ Address C n


/-- The book is chosen before the field and the two letters are specified. -/
theorem books (hm : 1 < Fintype.card C) :
    Nonempty (∀ n, AddressBook C n) := by
  have h (n : ℕ) : Nonempty (AddressBook C n) := by
    simpa only [AddressBook,Index,Word,Address,Fintype.card_fin] using
      address_embedding hm n
  exact ⟨fun n => Classical.choice (h n)⟩

theorem fits {m : ℕ} (hm : 1 < m) :
    ∀ᶠ n : ℕ in atTop, addr m n + (n - addr m n - copies m n * block m n) +
        copies m n * block m n = n := by
  filter_upwards [(addr_rate hm).eventually_lt_const zero_lt_one,
    eventually_gt_atTop 0] with n he hn
  have ha : addr m n < n := by
    exact_mod_cast (div_lt_one (by positivity : (0:ℝ)<n)).mp he
  have hc : copies m n * block m n ≤ n - addr m n := Nat.div_mul_le_self ..
  omega

def bits (book : AddressBook C n) (u v : k) :
    Address C n → Pad C n → (Index C n → Word C n) → k :=
  table book u v

def reads (letter : ι → C → L) (n : ℕ) (i : ι)
    (ae : Address C n × Pad C n) :=
  ((fun j => letter i (ae.1 j)),fun j => letter i (ae.2 j))

variable [Fintype ι] [DecidableEq L] {n : ℕ}

theorem fold_bits (hm : 1 < Fintype.card C)
    (letter : ι → C → L) (sep : Function.Injective fun c i => letter i c)
    (book : AddressBook C n) {u v : k} (ne : u ≠ v)
    {N : ((Index C n → Word C n) → k) → ℝ} (hf : Fold N)
    {y : ℝ} (hp : ∀ a, N (slice (reads letter n) a (bits book u v)) ≤ exp y)
    (f : Word C n → k) :
    N (fun x => ∏ i, f (x i)) ≤ 2 *
      (((copies (Fintype.card C) n : ℝ)+1) ^ size (Fintype.card C) n) * exp y := by
  have hx : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  let pad : Pad C n := fun _ => Classical.choice hx
  have h := finite_bound (reads letter n) (strings _ sep) book pad ne hf hp f
  simpa only [Index,Word,Fintype.card_fun,Fintype.card_fin,size] using h

end Pattern
end PhasePrices
