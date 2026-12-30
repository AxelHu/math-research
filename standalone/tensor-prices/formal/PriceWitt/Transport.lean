module

public import PriceWitt.Slices
public import PricePolar.Differences

/-! Transport edge locality to a path of scalar blocks. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Witt.Path

open PhasePrices.Polar Finset
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] {I J : Type*} [Fintype I] [Fintype J]
variable {p : ℕ} [hp : Fact p.Prime] [CharP K p] {a : ℕ}

variable {A : Type*} [AddCommGroup A] {d : ℕ}

private theorem local_zero {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (L : J → G →+ H) : Local L (0 : G → A) :=
  ⟨0,fun _ => by simp⟩

theorem local_sum {G H T : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype T]
    {L : J → G →+ H} {f : T → G → A} (hf : ∀ t, Local L (f t)) :
    Local L (fun x => ∑ t, f t x) := by
  choose h hh using hf
  exact ⟨fun j y => ∑ t, h t j y, fun x => by simp_rw [hh]; rw [sum_comm]⟩

/-- Embed a coefficient vector on one edge by padding the other blocks with zeros. -/
def pad (b t : Fin a) (v : Bool × I → K) (w : Fin a × I) : K :=
  if w.1 = b then v (true,w.2) else if w.1 = t then v (false,w.2) else 0

def pair (r : Fin a → I → ℕ) (b t : Fin a) : Bool → I → ℕ :=
  fun s => if s then r b else r t

/-- Every required two-block letter is represented, allowing rescaling. -/
def Covers (p : ℕ) (r : Fin a → I → ℕ) (c : J → Fin a × I → K) : Prop :=
  ∀ b t : Fin a, b.val + 1 = t.val → ∀ v : matching K p (pair r b t),
    ∃ (j : J) (z : K), pad b t v.val = z • c j

omit [Fintype K] [CharP K p] hp in
theorem pad_form {b t : Fin a} (h : b.val + 1 = t.val)
    (v : Bool × I → K) (x : Fin a × I → K) :
    formOf (pad b t v) x = ∑ w : Bool × I, v w * x (if w.1 then b else t,w.2) := by
  have hb : b ≠ t := by intro e; subst t; omega
  change ∑ w, pad b t v w * x w = _
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [← sum_subset (subset_univ ({b,t} : Finset (Fin a))) ?_, sum_pair hb]
  · simp [pad, hb.symm]
  intro u _ hu
  simp only [mem_insert, mem_singleton, not_or] at hu
  simp [pad, hu]

omit [Fintype K] [CharP K p] in
theorem pad_row [Nonempty I] {b t : Fin a} (h : b.val + 1 = t.val)
    {r : Fin a → I → ℕ} (v : matching K p (pair r b t)) :
    PathRow p r (pad b t v.val) := by
  have hb : b ≠ t := by intro e; subst t; omega
  apply PathRow.edge _ _ b t h
  · simpa [blockValue, pad, hb.symm, endpoint, pair] using v.property.2
  intro u ub ut
  exact ⟨Classical.arbitrary I, by simp [pad, ub, ut]⟩

/-- The contribution of a particular block and prescribed slot characters. -/
def part (p : ℕ) (r : Fin a → I → ℕ) (b : Fin a) (k : Fin d → ℕ) (φ : K →+ A)
    (x : Fin d → Fin a × I → K) : A :=
  φ (slice p (r b) k (fun j i => x j (b,i)))

variable [Nonempty I] [IsDivisibleBy A ℕ]
variable {r : Fin a → I → ℕ} {c : J → Fin a × I → K}

theorem covered_edge (ha : Fintype.card K = p^a) (ha2 : 2 ≤ a)
    (hr : ∀ b i, r b i < a) (hc : Covers p r c)
    {b t : Fin a} (h : b.val + 1 = t.val) (k : Fin d → ℕ) (φ : K →+ A) :
    Local (fun j => axes d (formOf (c j))) (part p r b k φ + part p r t k φ) := by
  let w := pair r b t
  have hw (s : Bool) (i : I) : w s i < a := by
    cases s
    · exact hr t i
    exact hr b i
  obtain ⟨f,hf⟩ := edge_local ha ha2 hw k φ
  let y := fun (x : Fin d → Fin a × I → K) (j : Fin d) (u : Bool × I) =>
    x j (if u.1 then b else t,u.2)
  let g := fun (v : matching K p w) (x : Fin d → Fin a × I → K) =>
    f v (joint (coordinate K p w) v (y x))
  have hg (v : matching K p w) : Local (fun j => axes d (formOf (c j))) (g v) := by
    obtain ⟨j,z,hz⟩ := hc b t h v
    have he (x : Fin d → Fin a × I → K) :
        joint (coordinate K p w) v (y x) = z • axes d (formOf (c j)) x := by
      funext u
      change (∑ q : Bool × I, v.val q * x u (if q.1 then b else t,q.2)) = z * formOf (c j) (x u)
      rw [← pad_form h, hz]
      change (∑ q, z * c j q * x u q) = z * ∑ q, c j q * x u q
      simp only [mul_assoc, mul_sum]
    unfold g
    simp_rw [he]
    exact Local.single j (fun t => f v (z • t))
  have he : part p r b k φ + part p r t k φ = fun x => ∑ v, g v x := by
    funext x
    have hh := hf (y x)
    simp only [map_add] at hh
    exact hh
  rw [he]
  exact local_sum hg

omit [IsDivisibleBy A ℕ] in
private theorem propagate {G H : Type*} [AddCommGroup G] [AddCommGroup H] {L : J → G →+ H}
    {f : Fin a → G → A} (he : ∀ b t : Fin a, b.val + 1 = t.val → Local L (f b + f t))
    (hz : ∃ b : Fin a, f b = 0) (b : Fin a) : Local L (f b) := by
  cases a with
  | zero => exact Fin.elim0 b
  | succ m =>
    have h (i : Fin (m+1)) : Local L (f 0) ↔ Local L (f i) := by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        refine ih.trans ⟨fun h => ?_, fun h => ?_⟩
        · simpa only [add_sub_cancel_left] using (he i.castSucc i.succ rfl).sub h
        simpa only [add_sub_cancel_right] using (he i.castSucc i.succ rfl).sub h
    obtain ⟨j,hj⟩ := hz
    exact (h b).mp ((h j).mpr (hj ▸ local_zero L))

/-- Edge sums determine all vertex terms as soon as one vertex is missing. -/
theorem local_slices (ha : Fintype.card K = p^a) (ha2 : 2 ≤ a)
    (hr : ∀ b i, r b i < a) (hc : Covers p r c)
    (k : Fin d → ℕ) (hm : ∃ b, ∀ u, ¬ Fits K p (r b) k u)
    (φ : K →+ A) (b : Fin a) :
    Local (fun j => axes d (formOf (c j))) (part p r b k φ) := by
  refine propagate (f := fun b => part p r b k φ)
    (fun _ _ h => covered_edge ha ha2 hr hc h k φ) ?_ b
  obtain ⟨t,ht⟩ := hm
  refine ⟨t, ?_⟩
  funext x
  simp [part, slice, ht]

/-- Local polar difference assuming only the absence of one vertex for
each positive joint slot pattern. -/
theorem path_difference (ha : Fintype.card K = p^a) (ha2 : 2 ≤ a)
    (hr : ∀ b i, r b i < a) (hc : Covers p r c)
    (hm : ∀ k : Fin d → ℕ, (∀ j, 0 < k j) → ∃ b, ∀ u, ¬ Fits K p (r b) k u)
    (φ : K →+ UnitAddCircle) (b : Fin a) :
    Local (fun j => axes d (formOf (c j))) (dd d (φ ∘ blockValue p r b)) := by
  have he : dd d (φ ∘ blockValue p r b) = fun x =>
      ∑ v : Fin d → Fin (Fintype.card K-1), part p r b (slots v) φ x := by
    funext x
    rw [dd, eval_character]
    change φ (dd d (blockValue p r b) x) = _
    rw [block_difference, map_sum]
    rfl
  rw [he]
  exact local_sum (f := fun v => part p r b (slots v) φ)
    fun v => local_slices ha ha2 hr hc _ (hm _ (fun _ => Nat.succ_pos _)) _ _

end PhasePrices.Witt.Path
