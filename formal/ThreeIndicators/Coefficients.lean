import ThreeIndicators.Radical
import ThreeIndicators.Monomials

/-! Packing preserves the four-coordinate expansion and both rounded bounds. -/

namespace ThreeIndicators
open Finset

def packFour (w n : ℕ) (f : ℕ → Four) : Four :=
  ⟨pack w n (fun i => (f i).a),pack w n (fun i => (f i).b),
   pack w n (fun i => (f i).c),pack w n (fun i => (f i).d)⟩

def Expansion.coeff {d : ℕ} (s : ℕ) (x : Expansion d) (i : ℕ) : Four :=
  ⟨x.a.coefficient s i,x.b.coefficient s i,x.c.coefficient s i,x.f.coefficient s i⟩

namespace Formula

variable {p : Formula} {s w : ℕ}

theorem coefficient_bound (p : Formula) (s i : ℕ) :
    weightBound (p.expansion.coeff s i) ≤ weightBound (p.count 1 1) := by
  rw [← expansion_count]
  simp only [weightBound,Expansion.coeff,Expansion.natural]
  have := p.expansion.a.count_bound s i
  have := p.expansion.b.count_bound s i
  have := p.expansion.c.count_bound s i
  have := p.expansion.f.count_bound s i
  omega

theorem packing (w : ℕ) (hs : p.deg < s) :
    p.count (radix w) (1 <<< ((w+1)*s)) =
      packFour w (s*s) (p.expansion.coeff s) := by
  have he : (1 <<< ((w+1)*s) : ℕ) = radix w ^ s := by
    rw [Nat.shiftLeft_eq,radix_eq,pow_mul,one_mul]
  rw [he,← expansion_count]
  simp only [Expansion.natural,Terms.digits w _ hs,packFour,Expansion.coeff]

theorem evaluation (u v : ℝ) (hs : p.deg < s) :
    p.eval u v =
      ∑ i ∈ range (s*s), (p.expansion.coeff s i).value * monomial s u v i := by
  rw [← expansion_eval]
  simp only [Expansion.real,Terms.value u v _ hs,Expansion.coeff,Four.value,
    combine,sum_mul,add_mul,sum_add_distrib]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

end Formula

variable {w n : ℕ} {f g : ℕ → Four}

theorem small_components {x : Four} (h : weightBound x < top w) :
    x.a < radix w ∧ x.b < radix w ∧ x.c < radix w ∧ x.d < radix w := by
  unfold weightBound at h
  rw [radix_double]
  omega

theorem lower_bound (x y : Four) : lower x y ≤ weightBound x := by
  unfold lower weightBound trim
  omega

theorem upper_bound (x y : Four) : upper x y ≤ weightBound x := by
  unfold upper weightBound trim
  omega

theorem packing_bounds
    (hf : ∀ i < n, weightBound (f i) < top w)
    (hg : ∀ i < n, weightBound (g i) < top w) :
    lower (packFour w n f) (packFour w n g) = pack w n (fun i => lower (f i) (g i)) ∧
    upper (packFour w n f) (packFour w n g) = pack w n (fun i => upper (f i) (g i)) := by
  have ha := pack_trim (f := fun i => (f i).a) (g := fun i => (g i).a)
    (fun i hi => (small_components (hf i hi)).1)
    (fun i hi => (small_components (hg i hi)).1)
  have hb := pack_trim (f := fun i => (f i).b) (g := fun i => (g i).b)
    (fun i hi => (small_components (hf i hi)).2.1)
    (fun i hi => (small_components (hg i hi)).2.1)
  have hc := pack_trim (f := fun i => (f i).c) (g := fun i => (g i).c)
    (fun i hi => (small_components (hf i hi)).2.2.1)
    (fun i hi => (small_components (hg i hi)).2.2.1)
  have hd := pack_trim (f := fun i => (f i).d) (g := fun i => (g i).d)
    (fun i hi => (small_components (hf i hi)).2.2.2)
    (fun i hi => (small_components (hg i hi)).2.2.2)
  simp only [lower,upper,packFour,pack_add,pack_mul,ha,hb,hc,hd,and_self]

end ThreeIndicators
