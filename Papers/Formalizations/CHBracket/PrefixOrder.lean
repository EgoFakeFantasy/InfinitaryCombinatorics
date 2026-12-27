import Formalizations.CHBracket.ConcreteFront
import Formalizations.CHBracket.OmegaFusion

/-!
# Conditions supported before a cut

A plan at a cut is freely extended by identity coordinates. Extensions
of the free continuation are exactly the conditions whose restrictions
extend the original plan. Protected addresses below the cut are read
from that restriction alone.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

namespace Plan

variable {n : ℕ} {S : Finset Λ} {p q r : Full D}

def BeforeCut (s : WithTop Λ) (p : Full D) := ∀ i ∈ p.supp, (i : WithTop Λ) < s

theorem before_top (p : Plan D s) : BeforeCut s (p.cut ⊤) :=
  fun i h => p.bounded i h.1

theorem resume_cut (p : Plan D s) : (p.cut ⊤).cut s = p :=
  (p.cut_cut le_top).trans p.cut_self

theorem discard (p : Plan D s) (t : WithTop Λ) : p ≤ (p.cut t).cut s := by
  refine ⟨fun _ e => e.1.1,fun _ e => e.1.1,fun x => ⟨trim t x (p.f x),?_,?_⟩⟩
  · funext i
    by_cases hs : (i : WithTop Λ) < s
    · rw [cut_f _ hs]
      by_cases h : (i : WithTop Λ) < t
      · rw [p.cut_f h,p.chart.apply (trim_same h)]
      simp [cut,trim,h]
    have h := p.fixed i (fun e => hs (p.bounded _ e)) x
    simp [cut,trim,hs,h]
  intro i ν e
  rw [cut_pay _ e.2,p.cut_pay e.1.2,p.early i ν _ _ (trim_same e.1.2)]

theorem le_resume {a : Plan D s} : p ≤ a.cut ⊤ ↔ p.cut s ≤ a :=
  ⟨fun h => (cut_mono h s).trans_eq (resume_cut a),
    fun h => (p.discard s).trans (cut_mono h ⊤)⟩

theorem BeforeCut.resume (h : BeforeCut s p) : (p.cut s).cut ⊤ = p := by
  apply Plan.ext
  · ext i
    exact ⟨fun e => e.1.1,fun e => ⟨⟨e,h i e⟩,WithTop.coe_lt_top _⟩⟩
  · funext x i
    rw [cut_f _ (WithTop.coe_lt_top i)]
    by_cases l : (i : WithTop Λ) < s
    · exact p.cut_f l x
    exact (ite_eq_right l).trans (p.fixed i (fun e => l (h _ e)) x).symm
  · ext a
    exact ⟨fun e => e.1.1,fun e =>
      ⟨⟨e,h _ (p.active _ e)⟩,WithTop.coe_lt_top _⟩⟩
  funext i ν x
  rw [cut_pay _ (WithTop.coe_lt_top i)]
  by_cases l : (i : WithTop Λ) < s
  · exact p.cut_pay l ν x
  simp [cut,l,p.unused i ν (fun e => l (h _ (p.active _ e))) x]

theorem BeforeCut.extends_iff (h : BeforeCut s p) : q ≤ p ↔ q.cut s ≤ p.cut s :=
  ⟨fun e => cut_mono e _,fun e => le_resume.mpr e |>.trans_eq h.resume⟩

theorem Pure.under_cut (l : Pure (S,n) p q) (a : BeforeCut s p)
    (front : ∀ i ∈ S, (i : WithTop Λ) < s) (e : r.cut s = q.cut s) :
    Pure (S,n) p r := by
  have sub : r ≤ p := a.extends_iff.mpr (e.le.trans (cut_mono l.sub _))
  refine ⟨sub,fun x i hi => ?_⟩
  have eq : Same i (p.f (pull sub x)) (p.f (pull l.sub x)) := by
    rw [apply_pull,apply_pull]
    intro j hj
    have lj := (WithTop.coe_le_coe.mpr hj).trans_lt (front i hi)
    rw [← r.cut_f lj,e,q.cut_f lj]
  rw [p.chart.atCut.mp eq i le_rfl]
  exact l.agree x i hi

theorem grow (p : Plan D s) (l : s ≤ t) : (p.cut t).cut ⊤ = p.cut ⊤ := by
  apply Plan.ext
  · ext i
    exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,(p.bounded _ e.1).trans_le l⟩,e.2⟩⟩
  · funext x i
    rw [cut_f _ (WithTop.coe_lt_top i),cut_f _ (WithTop.coe_lt_top i)]
    by_cases h : (i : WithTop Λ) < t
    · exact p.cut_f h x
    exact (ite_eq_right h).trans
      (p.fixed _ (fun e => h ((p.bounded _ e).trans_le l)) _).symm
  · ext a
    exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e =>
      ⟨⟨e.1,(p.bounded _ (p.active _ e.1)).trans_le l⟩,e.2⟩⟩
  funext i ν x
  rw [cut_pay _ (WithTop.coe_lt_top i),cut_pay _ (WithTop.coe_lt_top i)]
  by_cases h : (i : WithTop Λ) < t
  · exact p.cut_pay h _ _
  simp [cut,h,p.unused i ν (fun e => h ((p.bounded _ (p.active _ e)).trans_le l)) x]

end Plan

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
