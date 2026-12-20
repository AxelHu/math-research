import MobiusOverlaps.Products

/-! Length-n spellings carry independent choices of the digit and
the normal rotation. Distinct maps are actual functions on the
sphere, or their restrictions to the compactified axis. -/

noncomputable section
open Set Function
open scoped Classical
namespace MobiusOverlaps

def multiplicity {X Y : Type} [Fintype X] (f : X → Y) (y : Y) :=
  (Finset.univ.filter (fun x => f x = y)).card

namespace Example

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Spelling (n : ℕ) := Bits n × Bits n

def encode {n : ℕ} (w : Spelling n) : List Letter :=
  List.ofFn (fun j => (w.1 j,w.2 j))

@[simp] theorem encode_length {n : ℕ} (w : Spelling n) : (encode w).length = n := by
  simp [encode]

@[simp] theorem digits_of {n : ℕ} (w : Spelling n) :
    (encode w).map Prod.fst = List.ofFn w.1 := by
  rw [encode,List.map_ofFn]
  rfl

@[simp] theorem normals_of {n : ℕ} (w : Spelling n) :
    (encode w).map Prod.snd = List.ofFn w.2 := by
  rw [encode,List.map_ofFn]
  rfl

theorem encode_injective (n : ℕ) : Injective (@encode n) := by
  intro w z h
  have a := congrArg (List.map Prod.fst) h
  have b := congrArg (List.map Prod.snd) h
  rw [digits_of,digits_of] at a
  rw [normals_of,normals_of] at b
  exact Prod.ext (List.ofFn_injective a) (List.ofFn_injective b)

theorem all_spellings (w : List Letter) {n : ℕ} (size : w.length = n) :
    ∃ z : Spelling n, encode z = w := by
  subst n
  exact ⟨(fun j => (w.get j).1, fun j => (w.get j).2),List.ofFn_get w⟩

def full (n : ℕ) (w : Spelling n) := action (encode w)

def restricted (n : ℕ) (w : Spelling n) := restrictAxis (encode w)

def intrinsic (n : ℕ) (u : Bits n) := digits (List.ofFn u) ∘ Option.map axis

theorem full_injective (n : ℕ) : Injective (full n) :=
  full_free.comp (encode_injective n)

theorem restricted_iff {n : ℕ} (w z : Spelling n) :
    restricted n w = restricted n z ↔ w.1 = z.1 := by
  rw [restricted,restricted,same_restriction,digits_of,digits_of,List.ofFn_injective.eq_iff]

theorem restricted_eq {n : ℕ} (w : Spelling n) :
    restricted n w = intrinsic n w.1 := by
  rw [restricted,restrict_eq,digits_of]
  rfl

theorem intrinsic_injective (n : ℕ) : Injective (intrinsic n) := by
  intro u v h
  apply (restricted_iff (u,u) (v,v)).mp
  simpa only [restricted_eq] using h

theorem restricted_range (n : ℕ) : range (restricted n) = range (intrinsic n) := by
  ext f
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w.1,(restricted_eq w).symm⟩
  · rintro ⟨u,rfl⟩
    exact ⟨(u,u),restricted_eq _⟩

@[simp] theorem bits_card (n : ℕ) : Fintype.card (Bits n) = 2^n := by
  simp [Bits]

@[simp] theorem spellings_card (n : ℕ) : Fintype.card (Spelling n) = 4^n := by
  rw [Fintype.card_prod,bits_card,←mul_pow]
  norm_num

theorem full_count (n : ℕ) : (range (full n)).ncard = 4^n := by
  rw [Set.ncard_range_of_injective (full_injective n),Nat.card_eq_fintype_card,spellings_card]

theorem restricted_count (n : ℕ) : (range (restricted n)).ncard = 2^n := by
  rw [restricted_range,Set.ncard_range_of_injective (intrinsic_injective n),
    Nat.card_eq_fintype_card,bits_card]

theorem full_fibre (n : ℕ) (f : range (full n)) : multiplicity (full n) f.val = 1 := by
  obtain ⟨w,e⟩ := f.property
  rw [← e,multiplicity,Finset.card_filter]
  simp [(full_injective n).eq_iff]

theorem restricted_fibre (n : ℕ) (f : range (restricted n)) :
    multiplicity (restricted n) f.val = 2^n := by
  obtain ⟨w,e⟩ := f.property
  rw [← e,multiplicity,Finset.card_filter,Fintype.sum_prod_type]
  simp [restricted_iff]

end Example
end MobiusOverlaps
