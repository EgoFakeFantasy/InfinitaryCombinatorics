import Formalizations.CHBracket.StandardParameters
import Formalizations.CHBracket.MeasuredInaccessible

/-!
# The countable closure sentence expresses the hypothesis of Section 9

In the full universe the size, rank and sequence predicates have their
ordinary meanings. Inaccessibility follows from the local measures
and is not needed as a separate conjunct of the sentence.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Standard
open CountableModels Reflection

variable {κ : Cardinal.{0}}

def Witnesses (κ : Cardinal.{0}) := ∀ a : Z, Light κ a →
  ∃ W : World, W.U.card = κ ∧ W.hasWellOrders ∧ a ∈ W.U ∧
    K κ ∈ W.U ∧ ZFSet.vonNeumann κ.ord ∈ W.U ∧ W.omegaClosed ∧
    ∃ m : ModelMeasure W κ, m.Normal

theorem measured_graphs (u : ℵ₀ < κ) (p : Witnesses κ) : MeasuredGraphs κ := by
  intro Y size f
  let a := ZFSet.range fun i => graph (f i)
  have t : Light κ a := light_sequence u.le size fun i => graph_light u.le (f i)
  obtain ⟨W,_,_,h,b,_,c,m,_⟩ := p _ t
  exact ⟨m.source b c,fun i => World.down h (ZFSet.mem_range.mpr ⟨i,rfl⟩)⟩

theorem countable_supply (k : Z) :
    CountableSupply_d pairs k ↔ ∃ κ : Cardinal.{0}, SectionNine κ ∧ K κ = k := by
  constructor
  · rintro ⟨a,w,V,o,l,p⟩
    obtain ⟨κ,u,rfl⟩ := (initial k).mp a
    obtain rfl := Structure.IsOmega.eq_l sets_ext o omega_is
    obtain rfl := (layer κ.ord V).mp l
    have c : (K κ).card = κ := (Ordinal.card_toZFSet _).trans (card_ord κ)
    have t : Witnesses κ := by
      intro x h
      obtain ⟨U,D,⟨b,f,s,j,r⟩,m,n,q⟩ := p _ ((light_iff _).mpr h)
      obtain ⟨W,rfl⟩ := (model_iff _).mp b
      exact ⟨W,((size_iff _ _).mp s).trans c,(orders_iff _).mp f,n,j,m,
        (countable_iff _).mp r,measure_of_predicate q⟩
    exact ⟨κ,⟨MeasuredGraphs.inaccessible (measured_graphs u t) u,t⟩,rfl⟩
  rintro ⟨κ,⟨u,t⟩,rfl⟩
  have c : (K κ).card = κ := (Ordinal.card_toZFSet _).trans (card_ord κ)
  refine ⟨(initial _).mpr ⟨_,u.aleph0_lt,rfl⟩,_,_,omega_is,(layer _ _).mpr rfl,fun x a => ?_⟩
  obtain ⟨W,s,f,n,j,m,r,p,q⟩ := t x ((light_iff _).mp a)
  exact ⟨_,_,⟨model_of_world W,(orders_iff _).mpr f,(size_iff _ _).mpr
    (s.trans c.symm),j,(countable_iff _).mpr r⟩,m,n,predicate_of_measure p q⟩

theorem supply_sentence :
    sets.SatisfiesSentence hasSupply ↔ ∃ κ : Cardinal.{0}, SectionNine κ := by
  rw [Object.at_env _ sets.nonempty.some]
  refine (hasSupply_sat_l pairs sets_ext _).trans ⟨?_,?_⟩
  · rintro ⟨k,p⟩
    obtain ⟨κ,h,_⟩ := (countable_supply k).mp p
    exact ⟨κ,h⟩
  exact fun ⟨κ,h⟩ => ⟨_,(countable_supply _).mpr ⟨κ,h,rfl⟩⟩

end Standard
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
