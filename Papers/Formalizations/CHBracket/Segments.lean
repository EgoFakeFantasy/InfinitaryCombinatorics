import Formalizations.CHBracket.Scope
import Formalizations.CHBracket.PrefixOrder

/-!
# Reading names at an intermediate stage

A segment can end either just before a Sacks coordinate or just
after it. Its projection acts on the finite address cells. This lets
us use the same fusion and reading results at both kinds of cut.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}
  {H : Type} [Preorder H] {Y : Type}
open Plan

def SameBelow (s : WithTop Λ) (x y : A Λ) := ∀ i : Λ, (i : WithTop Λ) < s → x i = y i

def EarlyAt (s : WithTop Λ) (F : A Λ → Y) := ∀ x y, SameBelow s x y → F x = F y

theorem SameBelow.same {x y : A Λ} (e : SameBelow s x y) {i : Λ} (l : (i : WithTop Λ) < s) :
    Same i x y :=
  fun _ a => e _ ((WithTop.coe_le_coe.mpr a).trans_lt l)

theorem SameBelow.tag_eq {x y : A Λ} (e : SameBelow s x y) (U : Finset Λ) (n : ℕ)
    (z : A Λ) : SameBelow s (tag U (full (pattern U n x)) z) (tag U (full (pattern U n y)) z) := by
  intro i l
  simp [tag,full,pattern,e i l]

structure Segment (D : Λ → Type) [∀ i, Inhabited (D i)] (s : WithTop Λ)
    (H : Type) [Preorder H] where
  lift : H → Full D
  take : Full D → H
  proj : IsProjection take
  mono : Monotone lift
  section_id : ∀ p, take (lift p) = p
  earlier : ∀ q x, SameBelow s ((lift (take q)).f x) (q.f x)
  faces : ∀ p U n x y, SameBelow s x y →
    take (cell p U n x) = take (cell (lift (take p)) U n y)

theorem cut_cell (p q : Full D) (h : p.cut s = q.cut s) (U : Finset Λ) (n : ℕ)
    {x y} (e : SameBelow s x y) : (cell p U n x).cut s = (cell q U n y).cut s := by
  apply Plan.cut_eq
  · intro i l
    have m : i ∈ p.supp ↔ i ∈ q.supp := by
      have a : i ∈ (p.cut s).supp ↔ i ∈ (q.cut s).supp := h ▸ Iff.rfl
      exact ⟨fun u => (a.mp ⟨u,l⟩).1,fun u => (a.mpr ⟨u,l⟩).1⟩
    exact or_congr m Iff.rfl
  · intro i l z
    change p.f (tag U (full (pattern U n x)) z) i = q.f (tag U (full (pattern U n y)) z) i
    rw [← p.cut_f l,h,q.cut_f l]
    exact q.chart.apply ((e.tag_eq U n z).same l)
  · intro i l ν
    have a : (i,ν) ∈ (p.cut s).dom ↔ (i,ν) ∈ (q.cut s).dom := by rw [h]
    exact ⟨fun u => (a.mp ⟨u,l⟩).1,fun u => (a.mpr ⟨u,l⟩).1⟩
  intro i l ν z
  change p.pay i ν (tag U (full (pattern U n x)) z) = q.pay i ν (tag U (full (pattern U n y)) z)
  rw [← p.cut_pay l,h,q.cut_pay l]
  exact q.early _ _ _ _ ((e.tag_eq U n z).same l)

def through (D : Λ → Type) [∀ i, Inhabited (D i)] (s : WithTop Λ) :
    Segment D s (Plan D s) where
  lift p := p.cut ⊤
  take p := p.cut s
  proj := projection le_top
  mono _ _ e := cut_mono e _
  section_id := resume_cut
  earlier _ x i l := (cut_f _ (WithTop.coe_lt_top i) x).trans (cut_f _ l x)
  faces p U n _ _ e := cut_cell _ _ (resume_cut (p.cut s)).symm U n e

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
