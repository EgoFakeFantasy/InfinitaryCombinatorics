import Formalizations.CHBracket.PartEmbedding
import Formalizations.CHBracket.HostOrders
import Formalizations.CHBracket.RankParameter

/-!
# The three conditions of §9.1 from both ω₁-Ramsey hypotheses

Only one subset parameter is used. Recovery of the prescribed element
and of Vκ is internal to the collapsed source, after the pairing test
has been transferred from the host.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

open Reflection

theorem SubsetMeasures.localMeasures (h : SubsetMeasures κ) : LocalMeasures κ := by
  refine ⟨h.inaccessible,fun x t => ?_⟩
  obtain ⟨A,a,read⟩ := Collapse.encode h.1 t
  obtain ⟨V,w,M,s,p,c,d⟩ := h.2 A a
  have b := read M.W s.contains (s.recognizes h.1 w) (M.internal p (s.fixedK a))
  exact ⟨M.W,b,s.contains,s.omegaClosed h.1 c,d⟩

theorem AtHosts.sectionNine {P : ∀ {V : World}, Part V → Prop} (h : AtHosts κ P)
    (n : ∀ {V : World} (M : Part V), M.Indexed κ → P M →
      ∃ m : ModelMeasure M.W κ, m.Normal) : SectionNine κ := by
  have l := (h.measures (fun M s t => ⟨(n M s t).choose⟩)).inaccessible
  refine ⟨l,fun x t => ?_⟩
  obtain ⟨A,a,read⟩ := ranked_subset l t
  obtain ⟨θ,b,_,V,w,g⟩ := h.2 κ
  obtain ⟨M,y,s,p,c,d⟩ := g A a
  have z := s.recognizes h.1 (w.sequences h.1 b)
  obtain ⟨u,v⟩ := read M.W s.contains z (M.internal p (s.fixedK a))
  exact ⟨M.W,M.size.trans y,M.uncollapse.orders (w.orders (h.1.trans b)),u,
    s.contains,v,s.omegaClosed h.1 c,n M s d⟩

theorem OmegaOneRamsey.sectionNine (h : OmegaOneRamsey κ) : SectionNine κ := by
  refine AtHosts.sectionNine h ?_
  rintro V M s ⟨J⟩
  exact ⟨(J.seed s).measure,(J.seed s).normal⟩

theorem OmegaOneRamseyFilter.sectionNine (h : OmegaOneRamseyFilter κ) : SectionNine κ := by
  refine AtHosts.sectionNine (good_iff.mp h) ?_
  rintro V M s ⟨d⟩
  exact ⟨d.measure s h.1,d.induced_normal s h.1⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
