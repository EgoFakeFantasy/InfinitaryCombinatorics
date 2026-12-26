import InfinitaryCombinatorics.InnerModel.Guessing.Systems
import YesMetaZFC.SetTheory.Ideal.ClubIntersection

/-! # Internal clubs of simultaneous closure points

A binary formula supplies at least one possible bound for each index.
Choose a least such bound internally. The closure club of that function
then works for every earlier index at once.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Ideal

set_predicate Later / later_m (E i j) in M :=
  ⟪j ∈ E ∧ i ∈ j⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate GraphBound / graphBound_m (F i b) in M using I :=
  ⟪∀ X, Formula.satisfies_orderedPairMem_iff(i,X,F) → X ⊆ b⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w μ E : M.Domain}

theoremₛ closure_for (hw : M.IsOmega w) (wm : M.mem w μ)
    (reg : M.IsRegularCardinal I μ) {n : Nat} (φ : BinarySchema n) (env : Env M n)
    {P : M.Domain → M.Domain → Prop} (read : ∀ i j, φ.denote env i j ↔ P i j)
    (total : ∀ i, M.mem i μ → ∃ j, M.mem j μ ∧ P i j) :
    ∃ B, Oc_club_d μ B ∧ ∀ γ, M.mem γ B → M.IsLimitOrdinal γ ∧
      ∀ i, M.mem i γ → ∃ j, M.mem j γ ∧ P i j := by
  obtain_dep ⟨F,fn,pick⟩ := zf_least_in_ordinal_l Z φ env reg.isCardinal.1 (X := μ) (by
    intro i im
    obtain_dep ⟨j,jm,h⟩ := total i im
    exact ⟨j,jm,(read i j).mpr h⟩)
  obtain_dep ⟨B,club,all⟩ := oc_fn_club_l I Z hw wm reg fn
  refine ⟨B,club,?_⟩
  intro γ m
  obtain ⟨gm,lim,close⟩ := (all γ).mp m
  refine ⟨lim,?_⟩
  intro i ig
  obtain_dep ⟨j,_,ij⟩ := fn.2.1 i (reg.isCardinal.1.transitive γ gm i ig)
  exact ⟨j,close i j ig ij,(read i j).mp (pick i j ij).2.2⟩

theoremₛ accumulation_club (hw : M.IsOmega w) (wm : M.mem w μ)
    (reg : M.IsRegularCardinal I μ) (club : Oc_club_d μ E) :
    ∃ B, Oc_club_d μ B ∧ ∀ γ, M.mem γ B → Oc_acc_d E γ := by
  let φ : BinarySchema 1 := ⟨closedₛ later_m (.bound 2) (.bound 1) .newest⟩
  let env : Env M 1 := ⟨fun _ => E,fun _ => E⟩
  have read i j : φ.denote env i j ↔ Later E i j := readₛ later_sat_l ..
  obtain_dep ⟨B,cl,close⟩ := closure_for C hw wm reg φ env read (by
    intro i im
    obtain_dep ⟨j,je,ij⟩ := club.2 i im
    exact ⟨j,club.1.1 j je,je,ij⟩)
  refine ⟨B,cl,?_⟩
  intro γ m
  obtain ⟨lim,all⟩ := close γ m
  refine ⟨?_,?_⟩
  · obtain_dep ⟨i,ig⟩ := lim.2.1
    obtain_dep ⟨j,jg,je,_⟩ := all i ig
    exact ⟨j,jg,je⟩
  intro i ig
  obtain_dep ⟨j,jg,je,ij⟩ := all i ig
  exact ⟨j,jg,ij,je⟩

theoremₛ strict_bound (reg : M.IsRegularCardinal I μ)
    {X : M.Domain} (sub : M.MemberSubset X μ) (size : Below I X μ) :
    ∃ b, M.mem b μ ∧ M.MemberSubset X b := by
  obtain_dep ⟨a,am,xa⟩ := size
  obtain_dep ⟨i,im,h⟩ := (ZF.small_subset_bounded_l I Z reg sub am xa).exists_bound
  obtain_dep ⟨b,bm,ib⟩ := reg.isLimitOrdinal.2.2 i im
  refine ⟨b,bm,?_⟩
  intro x m
  rcases h x m with e | k'
  · exact e.symm ▸ ib
  exact (reg.isCardinal.1.mem bm).transitive i ib x k'

theoremₛ closed_on_graph (hw : M.IsOmega w) (wm : M.mem w μ)
    (reg : M.IsRegularCardinal I μ) {F R : M.Domain}
    (fn : M.IsSetFunctionFromTo I F μ R)
    (small : ∀ i X, M.PairMember I i X F → M.MemberSubset X μ ∧ Below I X μ) :
    ∃ B, Oc_club_d μ B ∧
      ∀ γ, M.mem γ B → ∀ i X, M.mem i γ → M.PairMember I i X F → M.MemberSubset X γ := by
  let φ : BinarySchema 1 := ⟨closedₛ graphBound_m (.bound 2) (.bound 1) .newest⟩
  let env : Env M 1 := ⟨fun _ => F,fun _ => F⟩
  have read i b : φ.denote env i b ↔ GraphBound I F i b := readₛ graphBound_sat_l I ..
  obtain_dep ⟨B,club,close⟩ := closure_for C hw wm reg φ env read (by
    intro i im
    obtain_dep ⟨X,_,ix⟩ := fn.2.2 i im
    obtain_dep ⟨b,bm,xb⟩ := strict_bound C reg (small i X ix).1 (small i X ix).2
    exact ⟨b,bm,fun Y iy => fn.1.2 i X Y ix iy ▸ xb⟩)
  refine ⟨B,club,?_⟩
  intro γ m i X ig ix
  obtain ⟨lim,all⟩ := close γ m
  obtain_dep ⟨b,bg,h⟩ := all i ig
  exact fun x hx => lim.1.transitive b bg x (h X ix x hx)

end InfinitaryCombinatorics.DoddJensen.Guessing
