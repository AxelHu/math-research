import PeakFlat.CrossBlockPhaseTails
import PeakFlat.MultipeakTransferBound

/-! A block whose other centers lie beyond its two padded boundaries
has a length-independent trim error for its actual transfer. -/
noncomputable section
namespace PeakFlat.UniformMultipeakTrim
open Finset PeakFlat.LabeledPhaseTransfer PeakFlat.MultipeakTransferBound
  PeakFlat.IntegerPhaseTails PeakFlat.CrossBlockPhaseTails
variable {S E : Type*} [Fintype S] [Fintype E]

def cutoff (a : ℕ→ℤ→S→E→ℂ) (j₀ : ℤ) (L : ℕ) (n : ℕ) (s : S) (e : E) :
    ℂ := if L≤((n:ℤ)-j₀).natAbs then 1 else a n j₀ s e

def trimCap (C q : ℝ) (L : ℕ) := C*(2*(q^L/(1-q))+2*((2/(1-q))*(2*(q^L/(1-q)))))

theorem block_trim_geometric (p : S→E→ℝ) (next : S→E→S)
    (hp : ∀ s e,0≤p s e) (hm : ∀ s,∑ e,p s e=1)
    (a : ℕ→ℤ→S→E→ℂ) (hₐ : ∀ n j s e,‖a n j s e‖≤1) (J : Finset ℤ) (j₀ : ℤ) (hj₀ : j₀∈J)
    (q C : ℝ) (hq : 0≤q) (hq₁ : q<1) (hC : 0≤C)
    (hE : ∀ n j s e,‖a n j s e-1‖≤C*q^((n:ℤ)-j).natAbs) (t len L : ℕ)
    (hGap : ∀ j∈J.erase j₀,j≤(t:ℤ)-L ∨ (t:ℤ)+len+L≤j) :
    ∃ hB : ∀ n s e,‖cutoff a j₀ L n s e‖≤1,
    ‖products (fun n=>step p next (fun s e=>∏ j∈J,a n j s e) hp hm zero_le_one
      (fun s e=>product_phase_norm_le_one J _ (fun j=>hₐ n j s e))) t len -
      products (fun n=>step p next (cutoff a j₀ L n) hp hm zero_le_one (hB n)) t len‖ ≤
      trimCap C q L := by
  classical
  let ε (n : ℕ) := if L≤((n:ℤ)-j₀).natAbs then C*q^((n:ℤ)-j₀).natAbs else 0
  have hB (n s e) : ‖cutoff a j₀ L n s e‖≤1 := by
    unfold cutoff; split <;> simp [hₐ]
  have hLoc (n s e) : ‖a n j₀ s e-cutoff a j₀ L n s e‖≤ε n := by
    by_cases h : L≤((n:ℤ)-j₀).natAbs
    · simp only [cutoff,ε,h,if_true]
      exact hE n j₀ s e
    · simp [cutoff,ε,h]
  have hε (n : ℕ) : 0≤ε n := by dsimp [ε]; split <;> positivity
  have H := multipeak_block_operator_trim p next hp hm a (cutoff a j₀ L) hₐ hB J j₀ hj₀
    (fun n j=>C*q^((n:ℤ)-j).natAbs) ε hLoc hE hε (fun _ _=>by positivity) t len
  refine ⟨hB,H.trans ?_⟩
  let ns : Finset ℤ := (range len).image (fun n=>((t+n:ℕ):ℤ))
  let left := (J.erase j₀).filter (fun j=>j≤(t:ℤ)-L)
  let right := (J.erase j₀).filter (fun j=>¬j≤(t:ℤ)-L)
  have hCover : left∪right=J.erase j₀ := by
    ext j
    by_cases h : j≤(t:ℤ)-L
    · simp [left,right,h]
    · simp [left,right,h,lt_of_not_ge h]
  have hDis : Disjoint left right :=
    disjoint_left.mpr fun _ hi hj=>(mem_filter.mp hj).2 (mem_filter.mp hi).2
  have hns : ∀ n∈ns,(t:ℤ)≤n ∧ n≤(t:ℤ)+len := by
    intro n hn
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    have hk' := mem_range.mp hk
    push_cast
    omega
  have hl (j : ℤ) (hj : j∈left) : j≤(t:ℤ) ∧ L≤(j-(t:ℤ)).natAbs := by
    have H := (mem_filter.mp hj).2
    constructor
    · omega
    · apply Int.ofNat_le.mp
      rw [Int.natCast_natAbs,abs_of_nonpos (by omega : j-(t:ℤ)≤0)]
      omega
  have hr (j : ℤ) (hj : j∈right) : (t:ℤ)+len≤j ∧ L≤(j-((t:ℤ)+len)).natAbs := by
    have H := (hGap j (mem_filter.mp hj).1).resolve_left (mem_filter.mp hj).2
    constructor
    · omega
    · apply Int.ofNat_le.mp
      rw [Int.natCast_natAbs,abs_of_nonneg (by omega : 0≤j-((t:ℤ)+len))]
      omega
  have hE₁ := left_cross_tail ns left q hq hq₁ t L (fun n hn=>(hns n hn).1)
    (fun j hj=>(hl j hj).1) (fun j hj=>(hl j hj).2)
  have hE₂ := right_cross_tail ns right q hq hq₁ ((t:ℤ)+len) L (fun n hn=>(hns n hn).2)
    (fun j hj=>(hr j hj).1) (fun j hj=>(hr j hj).2)
  have hCross :
      ∑ n∈ns,∑ j∈J.erase j₀,q^(n-j).natAbs≤2*((2/(1-q))*(2*(q^L/(1-q)))) := by
    rw [←hCover]
    simp only [sum_union hDis,sum_add_distrib]
    exact (add_le_add hE₁ hE₂).trans_eq (by ring)
  have hLocal :
      ∑ n∈ns,(if L≤(n-j₀).natAbs then q^(n-j₀).natAbs else 0)≤2*(q^L/(1-q)) := by
    rw [←sum_filter]
    exact two_sided_geometric_tail _ q hq hq₁ j₀ L (fun j hj=>(mem_filter.mp hj).2)
  have hinj : Set.InjOn (fun n : ℕ=>((t+n:ℕ):ℤ)) (range len : Set ℕ) := by
    intro i hi j hj H
    change ((t+i:ℕ):ℤ)=((t+j:ℕ):ℤ) at H
    omega
  have hEq : (∑ n∈range len,(ε (t+n)+∑ j∈J.erase j₀,C*q^(((t+n:ℕ):ℤ)-j).natAbs)) =
      C*((∑ n∈ns,(if L≤(n-j₀).natAbs then q^(n-j₀).natAbs else 0))
        +(∑ n∈ns,∑ j∈J.erase j₀,q^(n-j).natAbs)) := by
    rw [mul_add,mul_sum,mul_sum,sum_image hinj,sum_image hinj,sum_add_distrib]
    congr 1
    · exact sum_congr rfl fun i _=> by dsimp [ε]; split <;> simp
    · exact sum_congr rfl fun i _=> by rw [mul_sum]
  rw [hEq]
  exact mul_le_mul_of_nonneg_left (add_le_add hLocal hCross) hC

#print axioms block_trim_geometric
end PeakFlat.UniformMultipeakTrim
