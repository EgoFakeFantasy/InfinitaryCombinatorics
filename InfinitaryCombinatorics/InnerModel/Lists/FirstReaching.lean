import InfinitaryCombinatorics.InnerModel.Lists.ArchiveDiagonal

/-! # The least comparison height reaching a given cut

A root at the cut itself is allowed. Consequently every candidate at
strictly lower height has critical point strictly below that cut.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


section
variable (p : M.Models KP)

set_predicate Reaches / reaches_m (w μ r F β a) in M using p :=
  ⟪∃ s d Y, Dj_short_d(w,r,s) ∧ β ⊆ d ∧ Compared(w,μ,F,s,d,a,Y)⟫

set_predicate FirstReaching / firstReaching_m (w μ r F β s d a Y) in M using p :=
  ⟪Dj_short_d(w,r,s) ∧ β ⊆ d ∧ Compared(w,μ,F,s,d,a,Y) ∧
    ∀ t ∈ a, ¬ Reaches(w,μ,r,F,β,t)⟫

set_predicate LowerRows / lowerRows_m (χ μ J R F β a) in M using p.1 :=
  ⟪∀ b ∈ β, χ ∈ b → ∃ u ∈ a, ∃ L, Ja_value_d(F,u,L) ∧ μ ∈ L ∧ RegularCut(L,β) ∧
    (∃ f ∈ L, rd_entry0_sat_l(b,f,J)) ∧ ∃ g ∈ L, rd_entry0_sat_l(b,g,R)⟫

end

variable {w χ μ r F J R T Γ β s d a Y : M.Domain}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

theoremₛ Compared.ordinal (h : Compared k w μ F s d a Y) : M.IsOrdinal d := by
  obtain_dep ⟨_,_,_,tag,_,_⟩ := h.2.2
  obtain_dep ⟨_,_,_,⟨_,_,_,code,m,_⟩,_⟩ := h.1
  obtain ⟨rfl,_,_⟩ := rd_triple_injective_l tag code
  exact (m.2.1.stage_l Z).ordinal

theoremₛ ArchiveTable.first (h : ArchiveTable k w χ μ r F J R T Γ) (bg : M.mem β Γ) :
    ∃ s d a Y, FirstReaching k w μ r F β s d a Y := by
  obtain_dep ⟨_,fn⟩ := h.1
  obtain_dep ⟨D,_,bd⟩ := fn.2.2 β (h.2.2.1.1.1 β bg)
  have row := h.2.1 β D bd
  obtain_dep ⟨u,e,b,V,_,short,be,cmp,_⟩ := row.2 (h.2.2.2 β bg).1
  have oe := (cmp.ordinal Z)
  have base : Reaches k w μ r F β b := ⟨u,e,V,short,oe.transitive β be,cmp⟩
  have ob := (cmp.1.level_l Z).1
  obtain_dep ⟨v,ov,suc⟩ := KP.ordinal_successor_l k ob
  obtainₛ A,read := ⟪a ∈ v | Reaches(w,μ,r,F,β,a)⟫
  obtain_dep ⟨a,aa,min⟩ := KP.mem_minimal_exists_d k ⟨b,(read b).mpr ⟨suc.predecessor_mem,base⟩⟩
  obtain_dep ⟨av,s,d,Y,hs,bd,run⟩ := (read a).mp aa
  exact ⟨s,d,a,Y,hs,bd,run,fun t ta ht =>
    min t ((read t).mpr ⟨ov.transitive a av t ta,ht⟩) ta⟩

theoremₛ FirstReaching.below (h : FirstReaching k w μ r F β s d a Y)
    (ob : M.IsOrdinal β) {s' d' u L : M.Domain}
    (short : Dj_short_d k w r s') (cmp : Compared k w μ F s' d' u L)
    (ua : M.mem u a) : M.mem d' β := by
  have no (le : M.MemberSubset β d') := h.2.2.2 u ua ⟨s',d',L,short,le,cmp⟩
  have od := cmp.ordinal Z
  rcases KP.ordinal_trichotomy_l k od ob with eq | lt | gt
  · exact (no (by rw [eq]; exact fun _ h => h)).elim
  · exact lt
  · exact (no (od.transitive _ gt)).elim

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

theoremₛ ArchiveTable.lower (h : ArchiveTable k w χ μ r F J R T Γ)
    (hw : M.IsOmega w) (stage : Dj_compare_stage_d k w μ F)
    (bg : M.mem β Γ) (first : FirstReaching k w μ r F β s d a Y) :
    LowerRows (M := M) χ μ J R F β a := by
  intro b bb cb
  have bm := stage.2.1.isCardinal.1.transitive β (h.2.2.1.1.1 β bg) b bb
  obtain_dep ⟨D,bd,row⟩ := h.at_index C bm
  obtain_dep ⟨t,e,u,L,B,_,_,cmp,lf,lg,archive,cuts⟩ := row.2 cb
  have cut := cuts β ((h.2.2.2 β bg).2 b bb D bd)
  have ua := higher_than_archive C hw stage first.1 first.2.2.1 first.2.1 cmp.1 archive cut
  obtain_dep ⟨_,_,_,_,_,run⟩ := cmp.2.2
  exact ⟨u,ua,L,cmp.2.1,run.stage_l.index,cut.1,lf,lg⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
