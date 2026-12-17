import TreeFactor
import MillerCone

/-! Internal Laver forcing. Above a common stem every node splits
immediately. The tree and its finite sequences live in the current model. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Laver
open YesMetaZFC.SetTheory.Descriptive

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Condition_d / condition_m (ω S p) in M using I :=
  ⟪fseq_space_sat_l(ω, ω, S) ∧ tree_sat_l(S, p) ∧
    ∃ s ∈ p, (∀ t ∈ p, t ⊆ s ∨ s ⊆ t) ∧
      ∀ t ∈ p, s ⊆ t → Miller.split_sat_l(ω, p, t)⟫

noncomputable def test : BinarySchema 1 :=
  { code := closedₛ condition_m (.bound 2) (.bound 1) .newest }

theoremₛ read (ω S p : M.Domain) : TreeFactor.Accept (M := M) test ω S p ↔
    Condition_d pairs ω S p := by
  unfold TreeFactor.Accept test
  exact readₛ condition_sat_l pairs Z.1
    (((⟨Surface.sp_cons ω Fin.elim0, fun _ => ω⟩ : Env M 1).push S).push p)
    (.bound 2) (.bound 1) .newest

theoremₛ full : TreeFactor.Full.{u} test := by
  intro N nz ω hw
  have hz := ZFC.models_zf_l nz
  let I := kpair_interpretation_l N nz.1 (KP.exists_pair (ZF.modelsKP hz))
  obtain_dep ⟨S, space⟩ := ZF.fseq_space_exists_l I hz hw ω
  obtain_dep ⟨o, empty, ho⟩ := hw.1.1
  have root := (space o).mpr ⟨o, ho, ds_empty_fun_l I empty⟩
  refine ⟨S, (read nz _ _ _).mpr ⟨space, ⟨fun _ h => h, fun _ _ _ h _ => h⟩,
    o, root, fun _ _ => Or.inr (fun a ha => (empty a ha).elim), ?_⟩, ?_⟩
  · intro t ht _ a ha
    obtain_dep ⟨b, next, hb⟩ := hw.1.2 a ha
    obtain_dep ⟨n, hn, ft⟩ := (space t).mp ht
    obtain_dep ⟨m, u, hm, fu, last⟩ := ZF.fseq_end_exists_l I hz hw hn ft hb
    exact ⟨b, hb, next.predecessor_mem, u, (space u).mpr ⟨m, hm, fu⟩, last⟩
  intro S' h
  exact nz.1.eq_of_same_members _ _ (fun t => (((read nz _ _ _).mp h).1 t).trans (space t).symm)

/-- The forgetful map preserves individual conditions. No complete
embedding or transfer of genericity to Miller forcing is asserted. -/
theoremₛ miller {ω S p} (hw : M.IsOmega ω) (h : Condition_d pairs ω S p) :
    Miller.MillerTree_d pairs ω S p := by
  obtain_dep ⟨space, tree, s, hs, stem, splits⟩ := h
  refine ⟨tree, ?_, ?_⟩
  · obtain_dep ⟨o, empty, zero⟩ := hw.1.1
    exact ⟨o, tree.2 _ hs _ ((space _).mpr ⟨o, zero, ds_empty_fun_l pairs empty⟩)
      (fun i hi => (empty i hi).elim), empty⟩
  intro t ht
  rcases stem t ht with ts | st
  · exact ⟨s, hs, ts, splits s hs (fun _ h => h)⟩
  exact ⟨t, ht, fun _ h => h, splits t ht st⟩

noncomputable def formula := TreeFactor.formula test

theoremₛ ordered : Definable.Ordered.{u} formula := TreeFactor.ordered _ full

end Laver
end InfinitaryCombinatorics.CountableSupport
