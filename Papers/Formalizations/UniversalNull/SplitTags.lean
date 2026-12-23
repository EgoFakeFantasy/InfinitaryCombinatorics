import Formalizations.UniversalNull.JointOrder
import Formalizations.UniversalNull.FreshTagRoom

/-! Any preparation can give an unused high tag either Boolean value.
An extension must respect old tags. This splits every joint condition
without changing its local algebra or the set of active marks. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal

variable {s : CutLaw} {Ω : Type u} [LinearOrder Ω]

theorem Prep.add_late_tag (p : Prep s Ω) {δ : Ω}
    (high : ∀ i, p.support.loc i < δ) (free : δ ∉ p.tags.dom) (v : p.Q) :
    ∃ q : Prep s Ω, q ≤ p ∧ δ ∈ q.tags.dom ∧
      (v = ⊥ → q.tags.val δ = ⊥) ∧ (v = ⊤ → q.tags.val δ = ⊤) := by
  let a : TagBook Ω p.Q := ⟨{δ},fun _ => v,
    (mk_le_aleph0_iff.mpr inferInstance).trans aleph0_le_continuum⟩
  have k : a.Sound p.diagram p.support.loc := by
    intro t m i _ l
    have e : t = δ := m
    exact False.elim ((high i).not_ge (e ▸ l.le))
  have full : (p.tags.merge a).Full := by
    intro x
    obtain ⟨i,m,e⟩ := p.full x
    have h := p.tags.merge_left a i m
    exact ⟨i,h.1,h.2.trans e⟩
  have r : a.Maps (p.tags.merge a) (Endpoint.ident _) :=
    TagBook.merge_right fun t m n => False.elim (free ((show t = δ from n) ▸ m))
  have l := r δ (show δ ∈ a.dom from rfl)
  let q : Prep s Ω := ⟨p.support,p.Q,p.diagram,p.good,p.tags.merge a,full,p.sound.merge k⟩
  have m : q ≤ p := ⟨Subset.rfl,DiagramMap.ident p.diagram p.good,p.tags.merge_left a⟩
  exact ⟨q,m,l.1,fun h => l.2.trans h,fun h => l.2.trans h⟩

theorem Joint.split_tags (large : 𝔠 < Order.cof Ω) (x : Joint s Ω) :
    ∃ y z : Joint s Ω, y ≤ x ∧ z ≤ x ∧ ¬ Compatible y z := by
  let p := x.base
  obtain ⟨δ,k⟩ := bound_small large
    (small_union p.tags.small (show #(range p.support.loc) ≤ 𝔠 from
      mk_range_le.trans p.support.node_size))
  have high (i) : p.support.loc i < δ := k _ (Or.inr (mem_range_self i))
  have free : δ ∉ p.tags.dom := fun h => (k _ (Or.inl h)).false
  obtain ⟨q,l,m,b,_⟩ := p.add_late_tag high free ⊥
  obtain ⟨r,n,o,_,t⟩ := p.add_late_tag high free ⊤
  refine ⟨x.lift l,x.lift n,x.lift_le l,x.lift_le n,?_⟩
  rintro ⟨z,⟨f,_⟩,⟨g,_⟩⟩
  have a := (Prep.tags_up (p := q) (q := z.base) f δ m).2
  have c := (Prep.tags_up (p := r) (q := z.base) g δ o).2
  rw [b rfl,BotHomClass.map_bot] at a
  rw [t rfl,TopHomClass.map_top] at c
  exact z.base.ne_bot (c.symm.trans a)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
