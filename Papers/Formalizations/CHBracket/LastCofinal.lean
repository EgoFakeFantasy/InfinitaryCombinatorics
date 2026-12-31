import Formalizations.CHBracket.TwoSentence
import Formalizations.CHBracket.RelativeBound
import Formalizations.CHBracket.AlternatingRule

/-!
# Going from unboundedly many indices to a two-color set
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

variable {κ X Y A B R C Q : S.Domain}
namespace Last
open Object
variable {F H U V D W L c d a b w p q x y : S.Domain}

include Z

theoremₛ unbounded_size (o : S.IsRegularCardinal pairs X) (s : S.MemberSubset H X)
    (u : ∀ i, S.mem i X → ∃ j, S.mem j H ∧ S.mem i j) : S.Equinumerous pairs X H := by
  obtain ⟨μ,m,h⟩ := ZFC.cardinal_rep_l pairs Z H
  have sub : S.MemberSubset X μ := by
    rcases KP.ordinal_trichotomy_l kp o.1.1 m.1 with rfl|v|v
    · exact fun _ a => a
    · exact m.1.transitive _ v
    obtain ⟨f,t⟩ := Structure.Equinumerous.symm zf pairs h
    obtain ⟨β,k,l⟩ := regular_cut Z o v s ⟨f,t.1⟩
    obtain ⟨j,w,b⟩ := u β k
    exact (KP.mem_irrefl_d kp β ((o.1.1.mem k).transitive _ (l _ w) _ b)).elim
  obtain ⟨_,j⟩ := h
  exact ZF.equinumerous_of_cardinalLessOrEqual zf pairs
    (le_comp zf (ZF.exists_inclusionInjection zf pairs sub) ⟨_,j.1⟩)
    (ZF.exists_inclusionInjection zf pairs s)

theoremₛ thin (o : S.IsRegularCardinal pairs X)
    (f : S.IsSetInjectionFromTo pairs F X κ)
    (s : S.MemberSubset H X) (u : ∀ i, S.mem i X → ∃ j, S.mem j H ∧ S.mem i j)
    (m : S.mem a d) (n : S.mem b d)
    (t : ∀ i j x y, S.mem i H → S.mem j H → Rd_entry_d i x F → Rd_entry_d j y F →
      i ≠ j → Edge_d pairs c x y a ∨ Edge_d pairs c x y b) :
    Thin_d pairs d X κ c := by
  obtain ⟨G,g⟩ := ZF.exists_restriction zf pairs F H
  have h := g.isSetFunctionFromTo f.1 s
  obtain ⟨Y,r⟩ := ZF.exists_range_of_setFunction zf pairs h.1 h.2.1
  have eq : S.Equinumerous pairs H Y := by
    refine ⟨G,⟨⟨h.1,h.2.1,?_⟩,?_⟩,?_⟩
    · intro i u
      obtain ⟨x,_,e⟩ := h.2.2 i u
      exact ⟨x,(r x).mpr ⟨i,e⟩,e⟩
    · exact fun _ _ _ i j => f.2 _ _ _ (((g.2 _ _).mp i).2) (((g.2 _ _).mp j).2)
    intro x v
    obtain ⟨i,k⟩ := (r _).mp v
    exact ⟨i,h.input_mem_of_pairMember k,k⟩
  refine ⟨Y,fun _ v => h.output_mem_of_pairMember ((r _).mp v).choose_spec,
    Structure.Equinumerous.trans zf pairs (unbounded_size Z o s u) eq,a,m,b,n,?_⟩
  intro x v y w ne
  obtain ⟨i,k⟩ := (r _).mp v
  obtain ⟨j,l⟩ := (r _).mp w
  obtain ⟨i',p⟩ := (g.2 _ _).mp k
  obtain ⟨j',q⟩ := (g.2 _ _).mp l
  exact t i j x y i' j' p q (fun e => ne (h.1.2 _ _ _ k (e.symm ▸ l)))

end Last
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
