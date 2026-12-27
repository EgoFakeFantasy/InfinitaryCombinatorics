import Formalizations.CHBracket.Segments

/-!
# Stopping between the Sacks real and its collapse

Erase just the payments at the named coordinate. A countable family
of locally constant values depending on the real and all the earlier
coordinates can then be attached to such a condition.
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

variable {i : Λ}

abbrev Half (D : Λ → Type) [∀ i, Inhabited (D i)] (i : Λ) (t : WithTop Λ) :=
  {p : Plan D t // ∀ ν, (i,ν) ∉ p.dom}

structure NextCut (i : Λ) (t : WithTop Λ) : Prop where
  lt : (i : WithTop Λ) < t
  last : ∀ j : Λ, (j : WithTop Λ) < t → j ≤ i

namespace Half

def erase (i : Λ) (p : Plan D t) : Half D i t :=
  ⟨{ p with
    dom := {a | a ∈ p.dom ∧ a.1 ≠ i}
    count := p.count.mono fun _ e => e.1
    active := fun a e => p.active a e.1
    pay := fun j ν => if j = i then fun _ => default else p.pay j ν
    unused := by
      intro j ν h x
      split
      · rfl
      next ne => exact p.unused j ν (fun e => h ⟨e,ne⟩) x
    early := by
      intro j ν x y h
      split
      · rfl
      · exact p.early _ _ _ _ h
    flat := by
      intro j ν
      split
      · exact flat_const _
      · exact p.flat _ _ },fun _ e => e.2 rfl⟩

theorem erase_mono (i : Λ) : Monotone (erase (D := D) (t := t) i) := by
  intro p q l
  have supp := Extends.supp l
  have dom := Extends.dom l
  refine ⟨supp,fun _ e => ⟨dom e.1,e.2⟩,fun x => ⟨pull l x,apply_pull l x,?_⟩⟩
  intro j ν h
  have ne : j ≠ i := h.2
  simp only [erase,ite_eq_right ne,pay_pull l x j ν h.1]

theorem erase_val (p : Half D i t) : erase i p.val = p := by
  refine Subtype.ext (Plan.ext rfl rfl ?_ ?_)
  · ext a
    refine ⟨fun e => e.1,fun e => ⟨e,?_⟩⟩
    rintro u
    exact p.property a.2 (by simpa [← u] using e)
  funext j ν x
  by_cases h : j = i
  · subst j
    simp [erase,p.val.unused i ν (p.property ν) x]
  simp [erase,h]

structure Payment (i : Λ) where
  dom : Set OmegaOne
  small : dom.Countable
  val : OmegaOne → A Λ → D i
  early : ∀ ν x y, Same i x y → val ν x = val ν y
  flat : ∀ ν, Flat (val ν)

def attach (lt : (i : WithTop Λ) < t) (p : Half D i t) (w : Payment (D := D) i) :
    Plan D t where
  supp := insert i p.val.supp
  small := p.val.small.insert _
  bounded j h := h.elim (fun e => e.symm ▸ lt) (p.val.bounded _)
  f := p.val.f
  chart := p.val.chart
  fixed j e := p.val.fixed j (fun h => e (.inr h))
  dom := p.val.dom ∪ Prod.mk i '' w.dom
  count := p.val.count.union (w.small.image _)
  active a e := by
    rcases e with e|⟨ν,_,rfl⟩
    · exact .inr (p.val.active _ e)
    exact .inl rfl
  pay := Function.update p.val.pay i (fun ν => if ν ∈ w.dom then w.val ν else fun _ => default)
  unused := by
    intro j ν h x
    by_cases e : j = i
    · subst j
      have no : ν ∉ w.dom := fun u => h (.inr ⟨ν,u,rfl⟩)
      simp [no]
    rw [Function.update_of_ne e]
    exact p.val.unused _ _ (fun u => h (.inl u)) _
  early := by
    intro j ν x y h
    by_cases e : j = i
    · subst j
      rw [Function.update_self]
      split
      · exact w.early _ _ _ h
      · rfl
    rw [Function.update_of_ne e]
    exact p.val.early _ _ _ _ h
  flat := by
    intro j ν
    by_cases e : j = i
    · subst j
      rw [Function.update_self]
      split
      · exact w.flat _
      · exact flat_const _
    rw [Function.update_of_ne e]
    exact p.val.flat _ _

end Half

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
