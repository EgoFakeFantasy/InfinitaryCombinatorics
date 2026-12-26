import Formalizations.CHBracket.Scope

/-!
# Continuously varying plans

Unlike a forcing condition over the base, a plan read from a
partition may use different supports on different clopen pieces.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {Γ : Type} [LinearOrder Γ] {D : Λ → Type} [∀ i, Inhabited (D i)]
  {E : Γ → Type} [∀ i, Inhabited (E i)] {s t u : WithTop Γ}

theorem Flat.finite_range {T Y : Type} [TopologicalSpace T] [CompactSpace T]
    {f : T → Y} (h : Flat f) : (range f).Finite := by
  obtain ⟨s,_,hs⟩ := isCompact_univ.elim_nhds_subcover (fun t => {u | f u = f t})
    (fun t _ => h t)
  refine (s.finite_toSet.image f).subset ?_
  rintro _ ⟨t,rfl⟩
  obtain ⟨u,k,e⟩ := mem_iUnion₂.mp (hs (mem_univ t))
  exact ⟨u,k,Eq.symm e⟩

theorem Flat.countable_union {T Y : Type} [TopologicalSpace T] [CompactSpace T]
    {f : T → Set Y} (h : Flat f) (ct : ∀ x, (f x).Countable) : (⋃ x, f x).Countable := by
  rw [← sUnion_range]
  exact h.finite_range.countable.sUnion (by rintro _ ⟨x,rfl⟩; exact ct x)

structure Varying (F : A Λ → Full E) : Prop where
  supp : Flat (fun x => (F x).supp)
  dom : Flat (fun x => (F x).dom)
  co : Continuous (fun z : A Λ × A Γ => (F z.1).f z.2)
  fl : ∀ i ν, Flat (fun z : A Λ × A Γ => (F z.1).pay i ν z.2)

namespace Varying
variable {F : A Λ → Full E}

omit [LinearOrder Λ] in
theorem compose (h : Varying F) {J : Type} {g : A J → A Λ} (cg : Continuous g) :
    Varying (F ∘ g) :=
  ⟨h.supp.comp cg,h.dom.comp cg,h.co.comp ((cg.comp continuous_fst).prodMk continuous_snd),
    fun i ν => (h.fl i ν).comp ((cg.comp continuous_fst).prodMk continuous_snd)⟩

omit [LinearOrder Λ] in
theorem inverse (h : Varying F) {Z : Type} [TopologicalSpace Z] {x : Z → A Λ} {y : Z → A Γ}
    (c : Continuous x) (e : Continuous fun z => (F (x z)).f (y z)) : Continuous y := by
  let f (z : A Λ × A Γ) := (z.1,(F z.1).f z.2)
  have closed : IsClosedEmbedding f := by
    refine (show Continuous f from continuous_fst.prodMk h.co).isClosedEmbedding ?_
    rintro ⟨a,b⟩ ⟨t,u⟩ g
    obtain ⟨rfl,k⟩ := Prod.mk.inj g
    exact Prod.ext rfl ((F _).chart.inj k)
  have joint : Continuous (fun z => (x z,y z)) :=
    closed.isEmbedding.continuous_iff.mpr (c.prodMk e)
  exact continuous_snd.comp joint

end Varying

namespace ReadsBlock
variable {a p : Full D} {W : Block a (fun q : Family D E ⊤ => q.base)}
    (h : ReadsBlock p W)

def fibre (x : A Λ) := (h.pick x).tail (h.arg x)

theorem varying : Varying h.fibre where
  supp := by
    intro x
    filter_upwards [h.flat x] with y e
    rw [fibre,e]; exact (h.pick x).supp _ _
  dom := by
    intro x
    filter_upwards [h.flat x] with y e
    rw [fibre,e]; exact (h.pick x).dom _ _
  co := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    refine ((h.pick z.1).cont.comp ((h.cont.comp continuous_fst).prodMk
      continuous_snd)).continuousAt.congr ?_
    filter_upwards [h.flat.comp continuous_fst z] with w e
    rw [fibre,show h.pick w.1 = h.pick z.1 from e]; rfl
  fl := by
    intro i ν z
    filter_upwards [h.flat.comp continuous_fst z,
      ((h.pick z.1).flat i ν).comp ((h.cont.comp continuous_fst).prodMk
        continuous_snd) z] with w e k
    rw [fibre,show h.pick w.1 = h.pick z.1 from e]
    exact k

theorem fibre_eq {q : Full D} {t : Family D E ⊤} (m : t ∈ W.parts) (l : q ≤ p)
    (k : q ≤ t.base) (y) : h.fibre (Plan.pull l y) = t.tail (Plan.pull k y) := by
  obtain ⟨u,v⟩ := h.agrees m l k y
  rw [fibre,u,v]

end ReadsBlock

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
