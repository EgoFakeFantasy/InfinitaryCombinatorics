import TreeFactor

/-! Perfect subtrees of 2^{<ω}. Silver additionally requires the
set of available next digits to depend only on the level. In particular
the digit at a nonsplitting level is uniform across all nodes. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace BinaryTree
open YesMetaZFC.SetTheory.Descriptive

variable (M : Structure.{u}) in
set_predicate Two_d / two_m (B) in M :=
  ⟪∃ o i, Formula.satisfies_isEmpty_iff(o) ∧ Formula.satisfies_isSuccessor_iff(i,o) ∧
    Formula.satisfies_isSuccessor_iff(B,i)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Perfect_d / perfect_m (ω B S p) in M using I :=
  ⟪two_sat_l(B) ∧ fseq_space_sat_l(ω,B,S) ∧ tree_sat_l(S,p) ∧
    (∃ o ∈ p, Formula.satisfies_isEmpty_iff(o)) ∧
    ∀ t ∈ p, ∃ u ∈ p, t ⊆ u ∧ ∀ a ∈ B, ∃ v ∈ p, fseq_end_sat_l(ω,v,u,a)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Uniform_d / uniform_m (ω B p) in M using I :=
  ⟪∀ n ∈ ω, ∀ s ∈ p, ∀ t ∈ p,
    Formula.satisfies_isSequenceOfLength_iff(s,n) →
    Formula.satisfies_isSequenceOfLength_iff(t,n) →
    ∀ a ∈ B, (∃ v ∈ p, fseq_end_sat_l(ω,v,s,a)) → ∃ u ∈ p, fseq_end_sat_l(ω,u,t,a)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Sacks_d / sacks_m (ω S p) in M using I :=
  ⟪∃ B, Perfect_d(ω,B,S,p)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Silver_d / silver_m (ω S p) in M using I :=
  ⟪∃ B, Perfect_d(ω,B,S,p) ∧ Uniform_d(ω,B,p)⟫

theoremₛ unique_space {ω B B' S T} (twoB : Two_d M B) (twoB' : Two_d M B')
    (space : Fseq_space_d pairs ω B S) (space' : Fseq_space_d pairs ω B' T) : T = S := by
  obtain_dep ⟨o,i,empty,one,two⟩ := twoB
  obtain_dep ⟨o',i',empty',one',two'⟩ := twoB'
  have eo := Z.1.eq_of_same_members o' o (fun x =>
    ⟨fun h => (empty' x h).elim, fun h => (empty x h).elim⟩)
  subst o'
  have ei := Z.1.eq_of_same_members i' i (fun x => (one' x).trans (one x).symm)
  subst i'
  have eb := Z.1.eq_of_same_members B' B (fun x => (two' x).trans (two x).symm)
  subst B'
  exact Z.1.eq_of_same_members _ _ (fun t => (space' t).trans (space t).symm)

theoremₛ full {ω} (hw : M.IsOmega ω) :
    ∃ S, Silver_d pairs ω S S ∧ ∀ T, Sacks_d pairs ω T T → T = S := by
  obtain_dep ⟨o, empty, ho⟩ := hw.1.1
  obtainₛ i, one := ⟪succₛ(o)⟫
  obtainₛ B, two := ⟪succₛ(i)⟫
  obtain_dep ⟨S, space⟩ := ZF.fseq_space_exists_l pairs zf hw B
  have children (t) (ht : M.mem t S) (a) (ha : M.mem a B) :
      ∃ u, M.mem u S ∧ Fseq_end_d pairs ω u t a := by
    obtain_dep ⟨n, hn, ft⟩ := (space t).mp ht
    obtain_dep ⟨m, u, hm, fu, last⟩ := ZF.fseq_end_exists_l pairs zf hw hn ft ha
    exact ⟨u, (space u).mpr ⟨m, hm, fu⟩, last⟩
  have root := (space o).mpr ⟨o, ho, ds_empty_fun_l pairs empty⟩
  refine ⟨S, ⟨B, ⟨⟨o, i, empty, one, two⟩, space,
    ⟨fun _ h => h, fun _ _ _ h _ => h⟩, ⟨o, root, empty⟩,
    fun t ht => ⟨t, ht, fun _ h => h, children t ht⟩⟩,
    fun _ _ _ _ t ht _ _ a ha _ => children t ht a ha⟩, ?_⟩
  rintro T ⟨B',twoB',space',_⟩
  exact unique_space Z ⟨o,i,empty,one,two⟩ twoB' space space'

theoremₛ forget {ω S p} (h : Silver_d pairs ω S p) : Sacks_d pairs ω S p := by
  obtain ⟨B, perfect, _⟩ := h
  exact ⟨B, perfect⟩

end BinaryTree

namespace Sacks
open BinaryTree

noncomputable def test : BinarySchema 1 :=
  { code := closedₛ sacks_m (.bound 2) (.bound 1) .newest }

theoremₛ read (ω S p : M.Domain) : TreeFactor.Accept (M := M) test ω S p ↔
    Sacks_d pairs ω S p := by
  unfold TreeFactor.Accept test
  exact readₛ sacks_sat_l pairs Z.1
    (((⟨Surface.sp_cons ω Fin.elim0, fun _ => ω⟩ : Env M 1).push S).push p)
    (.bound 2) (.bound 1) .newest

theoremₛ full : TreeFactor.Full.{u} test := by
  intro N nz ω hw
  obtain_dep ⟨S, top, unique⟩ := BinaryTree.full nz hw
  exact ⟨S, (read nz _ _ _).mpr (forget nz top),
    fun T h => unique T (((read nz _ _ _).mp h))⟩

noncomputable def formula := TreeFactor.formula test

theoremₛ ordered : Definable.Ordered.{u} formula := TreeFactor.ordered _ full

end Sacks

namespace Silver
open BinaryTree

noncomputable def test : BinarySchema 1 :=
  { code := closedₛ silver_m (.bound 2) (.bound 1) .newest }

theoremₛ read (ω S p : M.Domain) : TreeFactor.Accept (M := M) test ω S p ↔
    Silver_d pairs ω S p := by
  unfold TreeFactor.Accept test
  exact readₛ silver_sat_l pairs Z.1
    (((⟨Surface.sp_cons ω Fin.elim0, fun _ => ω⟩ : Env M 1).push S).push p)
    (.bound 2) (.bound 1) .newest

theoremₛ full : TreeFactor.Full.{u} test := by
  intro N nz ω hw
  obtain_dep ⟨S, top, unique⟩ := BinaryTree.full nz hw
  exact ⟨S, (read nz _ _ _).mpr top,
    fun T h => unique T (forget nz ((read nz _ _ _).mp h))⟩

noncomputable def formula := TreeFactor.formula test

theoremₛ ordered : Definable.Ordered.{u} formula := TreeFactor.ordered _ full

end Silver

end InfinitaryCombinatorics.CountableSupport
