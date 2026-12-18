import PeakFlat.LabeledWindowRank
import PeakFlat.PeakWindowFactorization

/-! Every sufficiently long finite prefix factors into one uniformly
controlled window for each selected center. -/
noncomputable section
namespace PeakFlat.EventuallyWindowRankOne
open Finset Filter Topology PeakFlat.LabeledPhaseTransfer PeakFlat.PeakWindows
  PeakFlat.PeakWindowFactorization PeakFlat.LabeledWindowRank PeakFlat.UniformMultipeakTrim
  PeakFlat.CentralTransferSandwich
variable {S E : Type*} [Fintype S] [Fintype E]

def clockSet (r : ℕ) (F : Finset ℕ) : Finset ℤ :=
  F.image (fun j=>((j*(4*r+3)+(2*r+1):ℕ):ℤ))

theorem eventual_window_rank_factors
    (p : S→E→ℝ) (next : S→E→S) (hp : ∀ s e,0≤p s e) (hm : ∀ s,∑ e,p s e=1)
    (a : ℤ→S→E→ℂ) (ha : ∀ j s e,‖a j s e‖≤1)
    (q C : ℝ) (hq : 0≤q) (hq₁ : q<1) (hC : 0≤C)
    (hE : ∀ j s e,‖a j s e-1‖≤C*q^j.natAbs)
    (proj : (S→ℂ)→L[ℂ](S→ℂ)) (θ : ℂ)
    (hL : (plain p next hp hm).comp proj=proj)
    (hR : proj.comp (plain p next hp hm)=proj)
    (r : ℕ) (F : Finset ℕ) (hF : F.Nonempty) :
    let A := multi p next hp hm a ha (clockSet r F)
    let ε := trimCap C q (r+1) +
      ‖products (clipped (onePeak p next hp hm a ha) (plain p next hp hm) r) 0 (4*r+3)-θ • proj‖
    ∀ᶠ N : ℕ in atTop,∃ ms : List ((S→ℂ)→L[ℂ](S→ℂ)),
      ms.length=F.card ∧ (∀ M∈ms,‖M-θ • proj‖≤ε) ∧
        ∀ v,products A 0 N v=ms.foldr (fun M x=>M x) v := by
  classical
  intro A ε
  let D := 4*r+3
  let l := F.sort (·≤·)
  have hs : l.Pairwise (·<·) := F.sortedLT_sort.pairwise
  have hn : l≠[] := by
    obtain ⟨i,hi⟩ := hF
    have hI : i∈l := (mem_sort _).mpr hi
    intro h; simp [h] at hI
  filter_upwards [eventually_ge_atTop (F.sup fun j=>(j+1)*D)] with N hN
  have hEnd (j : ℕ) (hj : j∈l) : (j+1)*D≤N :=
    (le_sup (f:=fun j=>(j+1)*D) ((mem_sort _).mp hj)).trans hN
  let ms := windowOps A D N 0 l
  refine ⟨ms,?_,?_,fun v=>(window_ops_exact A D N 0 l v hs (fun _ _=>zero_le _) hEnd (zero_le _) hn).symm⟩
  · rw [window_ops_length]
    exact length_sort (·≤·)
  · intro M hM
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hM
    have hwJ : w.index∈l := by
      rw [←windows_indices D N 0 l]
      exact List.mem_map_of_mem hw
    have ⟨hStart,hStop,hOld⟩ := windows_control D N 0 l [] hs (fun _ _=>zero_le _) hEnd
      (by simp) w hw
    simp only [List.nil_append] at hOld
    have hGap : ∀ j∈(clockSet r F).erase ((w.index*D+(2*r+1):ℕ):ℤ),
        j≤(w.start:ℤ)-(r+1:ℕ) ∨ (w.stop:ℤ)+(r+1:ℕ)≤j := by
      intro j hj
      obtain ⟨m,hm,he⟩ := mem_image.mp (mem_of_mem_erase hj)
      change ((m*(4*r+3)+(2*r+1):ℕ):ℤ)=j at he
      have hne : m≠w.index := by
        intro h
        subst m
        exact (ne_of_mem_erase hj) he.symm
      obtain hLeft|hRight := hOld m ((mem_sort _).mpr hm) hne
      · left
        rw [Nat.succ_mul] at hLeft
        change m*(4*r+3)+(4*r+3)≤w.start at hLeft
        have H : ((m*(4*r+3):ℕ):ℤ)+((4*r+3:ℕ):ℤ)≤(w.start:ℤ) := by exact_mod_cast hLeft
        have He : ((m*(4*r+3):ℕ):ℤ)+((2*r+1:ℕ):ℤ)=j := by simpa only [Nat.cast_add] using he
        have hR : ((2*r+1:ℕ):ℤ)+(r+1:ℕ)≤(4*r+3:ℕ) := by push_cast; omega
        linarith only [H,He,hR]
      · right
        change w.stop≤m*(4*r+3) at hRight
        have H : (w.stop:ℤ)≤((m*(4*r+3):ℕ):ℤ) := by exact_mod_cast hRight
        have He : ((m*(4*r+3):ℕ):ℤ)+((2*r+1:ℕ):ℤ)=j := by simpa only [Nat.cast_add] using he
        have hR : ((r+1:ℕ):ℤ)≤(2*r+1:ℕ) := by push_cast; omega
        linarith only [H,He,hR]
    have hOwn : ((w.index*D+(2*r+1):ℕ):ℤ)∈clockSet r F :=
      mem_image.mpr ⟨w.index,(mem_sort _).mp hwJ,rfl⟩
    have hStop' : w.index*D+(4*r+3)≤w.stop := by simpa only [Nat.add_mul,one_mul] using hStop
    exact one_window_rank_error p next hp hm a ha q C hq hq₁ hC hE proj θ hL hR
      r (w.index*D) w.start w.stop hStart hStop' (clockSet r F) hOwn hGap

#print axioms eventual_window_rank_factors
end PeakFlat.EventuallyWindowRankOne
