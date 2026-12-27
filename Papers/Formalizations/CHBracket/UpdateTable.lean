import Formalizations.CHBracket.CutTable

/-!
# Recognizing the replacement of a prefix

For a ground condition p, its old prefix x and a proposed prefix y,
the four equations below determine the updated condition if it exists.
Slot values are taken from y on its entire domain. Elsewhere we must
also pull back the old address.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable [OrderBot Λ] {Γ : Type} [LinearOrder Γ] [OrderBot Γ]
  {S T : Set Λ} {e : Λ → Γ} {p r : Iter Λ} {q t : Iter Γ}
open Plan

theorem Moves.change (m : Moves p q S e) (n : Moves r t S e) (l : p ≤ r)
    {x y} (xy : Coords S e x y) :
    Coords S e (pull l x) (pull (m.monotone n l) y) := by
  obtain ⟨z,h,fix⟩ := m.into.fill (pull l x) y
  have eq : z = pull (m.monotone n l) y := by
    apply t.chart.inj
    rw [apply_pull]
    funext j
    by_cases a : j ∈ e '' S
    · obtain ⟨i,hi,rfl⟩ := a
      rw [← n.out _ _ h _ hi,apply_pull]
      exact m.out _ _ xy _ hi
    rw [q.fixed _ (fun k => a (m.target.supp k)),t.fixed _ (fun k => a (n.target.supp k)),fix _ a]
  rwa [← eq]

structure Updates (p x y r : Iter Λ) : Prop where
  le : y ≤ x
  supp : r.supp = p.supp ∪ y.supp
  dom : r.dom = p.dom ∪ y.dom
  out : ∀ z, r.f z = p.f (pull le z)
  pay : ∀ i ν z, r.pay i ν z =
    if (i,ν) ∈ y.dom then y.pay i ν z else p.pay i ν (pull le z)

namespace Updates
variable {x y u : Iter Λ} {a b : Iter Γ}

theorem unique (h : Updates p x y r) (k : Updates p x y u) : r = u := by
  refine Plan.ext (h.supp.trans k.supp.symm) ?_ (h.dom.trans k.dom.symm) ?_
  · exact funext fun z => (h.out z).trans (k.out z).symm
  exact funext fun i => funext fun ν => funext fun z =>
    (h.pay i ν z).trans (k.pay i ν z).symm

theorem move (h : Updates p x y r) (m : Moves p q S e) (c : Moves x a S e)
    (d : Moves y b S e) (n : Moves r t S e) : Updates q a b t where
  le := d.monotone c h.le
  supp := by rw [n.supp,m.supp,d.supp,h.supp,image_union]
  dom := by rw [n.dom,m.dom,d.dom,h.dom,image_union]
  out z := by
    funext j
    have l : Coords S e (z ∘ e) z := fun _ _ => rfl
    by_cases w : j ∈ e '' S
    · obtain ⟨i,hi,rfl⟩ := w
      rw [← n.out _ _ l i hi,h.out]
      exact m.out _ _ (d.change c h.le l) _ hi
    rw [t.fixed j (fun a => w (n.target.supp a)),q.fixed j (fun a => w (m.target.supp a)),
      pull_fixed _ (fun a => w (d.target.supp a))]
  pay j ν z := by
    have l : Coords S e (z ∘ e) z := fun _ _ => rfl
    by_cases w : j ∈ e '' S
    · obtain ⟨i,hi,rfl⟩ := w
      apply Chip.ext
      rw [← n.pay _ _ l i hi,h.pay]
      by_cases a : (i,ν) ∈ y.dom
      · rw [ite_eq_left a,ite_eq_left ((d.mem_dom hi ν).mpr a)]
        exact d.pay _ _ l _ hi _
      rw [ite_eq_right a,ite_eq_right (mt (d.mem_dom hi ν).mp a)]
      exact m.pay _ _ (d.change c h.le l) _ hi _
    have nb : (j,ν) ∉ b.dom := fun a => w (d.target.supp (b.active _ a))
    rw [ite_eq_right nb,t.unused _ _ (fun a => w (n.target.supp (t.active _ a))),
      q.unused _ _ (fun a => w (m.target.supp (q.active _ a)))]

end Updates

def updateAt (p x y : Iter Λ) : Iter Λ :=
  if h : ∃ r, Updates p x y r then h.choose else p

theorem Updates.result {x y : Iter Λ} (h : Updates p x y r) : updateAt p x y = r := by
  have k : ∃ r, Updates p x y r := ⟨_,h⟩
  rw [updateAt,dite_eq_left k]
  exact k.choose_spec.unique h

theorem no_update {x y : Iter Λ} (h : ¬ y ≤ x) : updateAt p x y = p := by
  rw [updateAt,dite_eq_right (show ¬∃ r, Updates p x y r from fun ⟨_,e⟩ => h e.le)]

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
