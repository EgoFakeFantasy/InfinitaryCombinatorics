import Formalizations.CHBracket.Bundle

/-!
# Exact projections of continuous families

The inverse on each fibre varies jointly continuously, by compactness
of the address space. In particular a strengthening of any prefix of
a family lifts with exactly the specified prefix.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {Γ : Type} [LinearOrder Γ] {D : Λ → Type} [∀ i, Inhabited (D i)]
  {E : Γ → Type} [∀ i, Inhabited (E i)] {s t u : WithTop Γ}

namespace Family
open Plan

variable {p : Family D E s} {q : Family D E t}

def chart (p : Family D E s) (z : A Λ × A Γ) := (z.1,(p.tail z.1).f z.2)

theorem embedding (p : Family D E s) : IsClosedEmbedding p.chart := by
  refine (show Continuous p.chart from continuous_fst.prodMk p.cont).isClosedEmbedding ?_
  rintro ⟨x,y⟩ ⟨x',y'⟩ eq
  obtain ⟨rfl,h⟩ := Prod.mk.inj eq
  exact Prod.ext rfl ((p.tail _).chart.inj h)

theorem joint_pull {B : Type} [TopologicalSpace B] {f : B → A Λ} {z : B → A Γ}
    (hf : Continuous f) (hz : Continuous fun a => (p.tail (f a)).f (z a)) :
    Continuous z := by
  have k : Continuous (fun a => (f a,z a)) :=
    p.embedding.isEmbedding.continuous_iff.mpr (hf.prodMk hz)
  exact continuous_snd.comp k

variable (l : q ≤ p.cut t) (u : t ≤ s)

theorem tail_cut_le (x : A Λ) : q.tail x ≤ (p.tail (pull (base_mono l) x)).cut t :=
  tail_mono l x

theorem splice_address :
    Continuous (fun a : A Λ × A Γ => (pull (base_mono l) a.1,pull (tail_cut_le l a.1) a.2)) := by
  have k : Continuous (fun a : A Λ × A Γ => pull (base_mono l) a.1) :=
    (tri_pull _).cont.comp continuous_fst
  refine k.prodMk (joint_pull (p := p.cut t) k ?_)
  have eq : (fun a : A Λ × A Γ =>
      ((p.cut t).tail (pull (base_mono l) a.1)).f (pull (tail_cut_le l a.1) a.2)) =
      (fun a : A Λ × A Γ => (q.tail a.1).f a.2) :=
    funext fun a => apply_pull (tail_cut_le l a.1) a.2
  rw [eq]
  exact q.cont

def splice : Family D E s where
  base := q.base
  tail x := Plan.splice (tail_cut_le l x) u
  supp x y := by
    change (p.tail _).supp ∪ (q.tail x).supp = (p.tail _).supp ∪ (q.tail y).supp
    rw [q.supp x y,p.supp _ (pull (base_mono l) y)]
  dom x y := by
    change (p.tail _).dom ∪ (q.tail x).dom = (p.tail _).dom ∪ (q.tail y).dom
    rw [q.dom x y,p.dom _ (pull (base_mono l) y)]
  cont := p.cont.comp (splice_address l)
  flat i ν := by
    by_cases h : (i : WithTop Γ) < t
    · simp only [Plan.splice,ite_eq_left h]
      exact q.flat _ _
    simp only [Plan.splice,ite_eq_right h]
    exact (p.flat _ _).comp (splice_address l)

theorem splice_le : splice l u ≤ p :=
  ⟨show q.base ≤ p.base from base_mono l,fun x => Plan.splice_le (tail_cut_le l x) u⟩

@[simp] theorem cut_splice : (splice l u).cut t = q :=
  ext rfl (funext fun x => Plan.cut_splice (tail_cut_le l x) u)

theorem cut_projection (D : Λ → Type) [∀ i, Inhabited (D i)] (E : Γ → Type)
    [∀ i, Inhabited (E i)] (h : t ≤ s) :
    IsProjection (fun p : Family D E s => p.cut t) where
  mono _ _ k := cut_mono k _
  dense q := ⟨q.cut s,((q.cut_cut h).trans q.cut_self).le⟩
  lift _ _ k := ⟨splice k h,splice_le k h,(cut_splice k h).le⟩

end Family

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
