import InfinitaryCombinatorics.Forcing.Boolean.IterationForcing
import InfinitaryCombinatorics.Forcing.Boolean.Comparisons
import BinaryTerminal

/-! Two countable-support realizations of the same separation, with
the actual order of the iterand specified in each ZFC theorem. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate PerfectTwo_d / perfectTwo_m () bound in M using I :=
  ⟪∃ w k c P, Formula.satisfies_isOmega_iff(w) ∧ firstUncountable_sat_l(w,k) ∧
    nextCard_sat_l(k,c) ∧ Formula.satisfies_isPowerSet_iff(P,w) ∧
    Formula.satisfies_isCardinalOf_iff(c,P) ∧ boundAt_sat_l(w,k) ∧
    domAt_sat_l(w,k) ∧ splitAt_sat_l(w,k)⟫

end

def perfectTwo : Sentence := ⟨perfectTwo_m,perfectTwo_m_freeClosed⟩
def strictDC : Sentence := ⟨strictDC_m,strictDC_m_freeClosed⟩

namespace Iteration

theoremₛ perfect_read {M : Structure.{1}} (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η BinaryTree.terminal.formula) :
    Formula.satisfies η perfectTwo.formula ∧ Formula.satisfies η strictDC.formula := by
  obtain_dep ⟨w,k,c,P,base,b,d,s⟩ := (BinaryTree.terminal_sat_l (pairing z) z.1 η).mp sat
  obtain ⟨first,next⟩ := read_cardinals z base
  have hd := dom_at z base.1 d
  exact ⟨(perfectTwo_sat_l (pairing z) z.1 η).mpr
      ⟨w,k,c,P,base.1,first,next,base.2.2.2.1,base.2.2.2.2,bound_at z base.1 b,hd,split_at z base.1 s⟩,
    (strictDC_sat_l (pairing z) z.1 η).mpr
      ⟨w,P,k,c,base.1,base.2.2.2.1,hd,base.2.2.2.2,next.2.1⟩⟩

universe u
variable {G : Structure.{u}} (I : kpair_convention_l.Interpretation G) (hist : BinarySchema 3) in
set_predicate BuildPerfect_d / buildPerfect_m () bound in G using I, hist :=
  ⟪∀ ω κ γ P, groundCH_sat_l(ω,κ,γ,P) →
    ∃ δ b F K D V, Formula.satisfies_isSuccessor_iff(δ,γ) ∧
      binary_pred_anchor_l(rowₛ[δ,b,ω],F,K,ω) ∧ entry_sat_l(γ,D,F) ∧ entry_sat_l(γ,V,K) ∧
      row_stage_sat_l(γ,D,V,b) ∧ properRows_sat_l(ω,F,K) ∧
      force_all_anchor_sat_l[⟨perfectTwo_m,perfectTwo_m_freeClosed⟩] (rowₛ[],D,V,D)⟫

def buildPerfect (θ : UnarySchema 2) : Sentence :=
  ⟨buildPerfect_m (Definable.history θ true),buildPerfect_m_freeClosed _⟩

theoremₛ derives_perfect (L : BinarySchema 1) (top : TreeFactor.Full.{0} L)
    (spec : BinaryTree.Presents.{0} L) (keep : Derives ZFC (Bounding.forced (TreeFactor.formula L))) :
    Derives ZFC (buildPerfect (TreeFactor.formula L)) := by
  apply derive_on_countable_grounds
  intro G z enum onto η
  let θ := TreeFactor.formula L
  apply (buildPerfect_sat_l (pairing z) (Definable.history θ true) z.1 η).mpr
  intro ω κ γ P ground
  obtain_dep ⟨δ,b,F,K,D,V,last,it,hd,hv,st⟩ :=
    Definable.supported z θ true (TreeFactor.ordered L top) ground.1 ground.2.2.1.1
  have pr := (BinaryTree.presentation L top spec).projections
  obtain ⟨rule,proper⟩ := rules z ground.1 (Definable.factor z θ pr (Definable.nilEnv ω))
  refine ⟨δ,b,F,K,D,V,last,(Definable.history_iff z θ true ω δ b F K).mpr it,hd,hv,st,
    row_iteration_proper_l z ground.1 rule proper it,?_⟩
  intro p hp nz
  apply forces_countable_l st.order (ZFC.models_zf_l z) enum onto perfectTwo_m
    perfectTwo_m_freeClosed _ (fun i => Fin.elim0 i) hp nz
  intro U gen _ ξ _
  exact read_small (a := BinaryTree.terminal) (b := perfectTwo) (c := strictDC)
    perfect_read (preserves_zfc_l st.order z gen) ξ
    (BinaryTree.terminal_generic z L top spec keep ground it hd hv gen ξ)

end Iteration

def buildSacks : Sentence := Iteration.buildPerfect CountableSupport.Sacks.formula

theorem derives_buildSacks : Derives ZFC buildSacks :=
  Iteration.derives_perfect _ CountableSupport.Sacks.full CountableSupport.Sacks.presents
    CountableSupport.Sacks.derives_bounding_iteration

theorem sacks_model :
    ∃ M : Structure.{1}, M.Models (YesMetaZFC.SetTheory.Theory.insert perfectTwo
      (YesMetaZFC.SetTheory.Theory.insert strictDC (withSentence BinaryTree.terminal))) := by
  obtain ⟨M,h⟩ := BinaryTree.model _ CountableSupport.Sacks.full CountableSupport.Sacks.presents
    CountableSupport.Sacks.derives_bounding_iteration CountableSupport.Sacks.long_extension
  exact ⟨M,Iteration.extend h Iteration.perfect_read⟩

theorem sacks_concrete :
    Consistent (YesMetaZFC.SetTheory.Theory.insert perfectTwo ZFC) ∧
      Consistent (YesMetaZFC.SetTheory.Theory.insert strictDC ZFC) := by
  obtain ⟨_,h⟩ := sacks_model
  exact Iteration.both_consistent h

def buildSilver : Sentence := Iteration.buildPerfect CountableSupport.Silver.formula

theorem derives_buildSilver : Derives ZFC buildSilver :=
  Iteration.derives_perfect _ CountableSupport.Silver.full CountableSupport.Silver.presents
    CountableSupport.Silver.derives_bounding_iteration

theorem silver_model :
    ∃ M : Structure.{1}, M.Models (YesMetaZFC.SetTheory.Theory.insert perfectTwo
      (YesMetaZFC.SetTheory.Theory.insert strictDC (withSentence BinaryTree.terminal))) := by
  obtain ⟨M,h⟩ := BinaryTree.model _ CountableSupport.Silver.full CountableSupport.Silver.presents
    CountableSupport.Silver.derives_bounding_iteration CountableSupport.Silver.long_extension
  exact ⟨M,Iteration.extend h Iteration.perfect_read⟩

theorem silver_concrete :
    Consistent (YesMetaZFC.SetTheory.Theory.insert perfectTwo ZFC) ∧
      Consistent (YesMetaZFC.SetTheory.Theory.insert strictDC ZFC) := by
  obtain ⟨_,h⟩ := silver_model
  exact Iteration.both_consistent h

end InfinitaryCombinatorics.Forcing.Boolean
