import InfinitaryCombinatorics.Forcing.Boolean.IterationForcing
import ClassicalModels
import LaverValues

/-! The countable-support Laver model, read in the common sentence language. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

namespace Iteration
variable {M : Structure.{1}}

theoremₛ laver_read (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η Laver.terminal.formula) :
    Formula.satisfies η laverTwo.formula ∧ Formula.satisfies η longBD.formula := by
  obtain_dep ⟨w,k,c,P,base,b,d⟩ := (Laver.terminal_sat_l (pairing z) z.1 η).mp sat
  obtain ⟨hd,next⟩ := read_base z base d
  have ub := bound_at z base.1 b
  exact ⟨(laverTwo_sat_l (pairing z) z.1 η).mpr ⟨w,k,c,P,hd,next,ub⟩,
    (longBD_sat_l (pairing z) z.1 η).mpr ⟨w,k,c,P,base.1,hd.2.1,next.2.1,
      base.2.2.2.1,base.2.2.2.2,ub,hd.2.2.2.2.2⟩⟩

end Iteration

theoremₛ laver_model :
    ∃ M : Structure.{1}, M.Models (YesMetaZFC.SetTheory.Theory.insert laverTwo
      (YesMetaZFC.SetTheory.Theory.insert longBD (withSentence Laver.terminal))) := by
  obtain_dep ⟨G,z,_,_,ω,κ,γ,P,_,_,_,_,D,V,U,ground,_,it,hd,hv,_,gen,ez⟩ :=
    Laver.long_extension
  let N := extension_l G (ZFC.models_zf_l z) D V D U
  refine ⟨N,Iteration.extend (old := Laver.terminal) ?_ Iteration.laver_read⟩
  refine ⟨ez.1,fun s hs => ?_⟩
  rcases hs with h | rfl
  · exact ez.2 s h
  rw [Structure.satisfiesSentence_iff]
  exact fun f => Laver.terminal_generic z ground it hd hv gen ⟨Fin.elim0,f⟩

theorem laver_concrete :
    Consistent (YesMetaZFC.SetTheory.Theory.insert laverTwo ZFC) ∧
      Consistent (YesMetaZFC.SetTheory.Theory.insert longBD ZFC) := by
  obtain ⟨_,h⟩ := laver_model
  exact Iteration.both_consistent h

universe u
variable {G : Structure.{u}} (I : kpair_convention_l.Interpretation G) in
set_predicate BuildLaver_d / buildLaver_m () bound in G using I :=
  ⟪∀ ω κ γ P, groundCH_sat_l(ω,κ,γ,P) →
    ∃ δ b F K D V, Formula.satisfies_isSuccessor_iff(δ,γ) ∧
      binary_pred_anchor_l[Definable.history Laver.formula true] (rowₛ[δ,b,ω],F,K,ω) ∧
      entry_sat_l(γ,D,F) ∧ entry_sat_l(γ,V,K) ∧ row_stage_sat_l(γ,D,V,b) ∧
      properRows_sat_l(ω,F,K) ∧
      force_all_anchor_sat_l[⟨laverTwo_m,laverTwo_m_freeClosed⟩] (rowₛ[],D,V,D)⟫

def buildLaver : Sentence := ⟨buildLaver_m,buildLaver_m_freeClosed⟩

theoremₛ derives_buildLaver : Derives ZFC buildLaver := by
  apply derive_on_countable_grounds
  intro G z enum onto η
  apply (buildLaver_sat_l (pairing z) z.1 η).mpr
  intro ω κ γ P ground
  obtain_dep ⟨δ,b,F,K,D,V,last,it,hd,hv,proper⟩ :=
    Laver.proper_iteration z ground.1 ground.2.2.1.1
  have st := it.1.stages γ D V hd hv
  refine ⟨δ,b,F,K,D,V,last,(Definable.history_iff z _ true ω δ b F K).mpr it,hd,hv,st,proper,?_⟩
  intro p hp nz
  apply forces_countable_l st.order (ZFC.models_zf_l z) enum onto laverTwo_m
    laverTwo_m_freeClosed _ (fun i => Fin.elim0 i) hp nz
  intro U gen _ ξ _
  exact Iteration.read_small (a := Laver.terminal) (b := laverTwo) (c := longBD)
    Iteration.laver_read (preserves_zfc_l st.order z gen) ξ
    (Laver.terminal_generic z ground it hd hv gen ξ)

end InfinitaryCombinatorics.Forcing.Boolean
