import InfinitaryCombinatorics.InnerModel.Guessing.Closure

/-! # Coding a family of small lists by a single sequence

Indices not coding a countably infinite subset are filled with ω.
Closure under all earlier lists puts the useful codes strictly before
the same target. The original domain can be any subset of μ.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Ideal
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Decode / decode_m (w μ c i T) in M using I :=
  ⟪Counted(w,μ,T) ∧ ∀ U, Formula.satisfies_orderedPairMem_iff(U,i,c) →
    Counted(w,μ,U) → Formula.satisfies_extensionalEq_iff_eq(U,T)⟫

set_predicate CodeBound / codeBound_m (F c i b) in M using I :=
  ⟪∀ Q, Formula.satisfies_orderedPairMem_iff(i,Q,F) →
    ∀ T ∈ Q, ∀ j, Formula.satisfies_orderedPairMem_iff(T,j,c) → j ∈ b⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w μ U c F J R : M.Domain}

theoremₛ decode_sequence (mo : M.IsOrdinal μ) (wm : M.mem w μ)
    (inj : M.IsSetInjectionFromTo I c U μ) :
    ∃ D, Sequence I w μ D ∧ ∀ T i, M.PairMember I T i c → Counted I w μ T →
      M.PairMember I i T D := by
  let φ : BinarySchema 3 :=
    ⟨closedₛ decode_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let env : Env M 3 := ⟨Fin.cases w (Fin.cases μ (fun _ => c)),fun _ => w⟩
  have read i T : φ.denote env i T ↔ Decode I w μ c i T := readₛ decode_sat_l I Z.1 ..
  obtain_dep ⟨R,D,fn,pick⟩ := choose_graph C φ env read (X := μ) (by
    intro i _
    by_cases hit : ∃ T, M.PairMember I T i c ∧ Counted I w μ T
    · obtain_dep ⟨T,ti,count⟩ := hit
      exact ⟨T,count,fun V vi _ => inj.2 V T i vi ti⟩
    exact ⟨w,⟨mo.transitive w wm,Structure.Equinumerous.refl Z I w⟩,
      fun T ti h => (hit ⟨T,ti,h⟩).elim⟩)
  refine ⟨D,⟨⟨R,fn⟩,fun i T h => (pick i T h).1⟩,?_⟩
  intro T i ti count
  obtain_dep ⟨V,_,iv⟩ := fn.2.2 i (inj.1.output_mem_of_pairMember ti)
  exact ((pick i V iv).2 T ti count).symm ▸ iv

theoremₛ code_club (hw : M.IsOmega w) (wm : M.mem w μ)
    (reg : M.IsRegularCardinal I μ) (fn : M.IsSetFunctionFromTo I F J R)
    (size : ∀ i Q, M.PairMember I i Q F → Below I Q μ)
    (covered : ∀ i Q, M.PairMember I i Q F → M.MemberSubset Q U)
    (inj : M.IsSetInjectionFromTo I c U μ) :
    ∃ B, Oc_club_d μ B ∧ ∀ γ, M.mem γ B → ∀ i Q, M.mem i γ →
      M.PairMember I i Q F → ∀ T, M.mem T Q → ∀ j, M.PairMember I T j c → M.mem j γ := by
  let φ : BinarySchema 2 :=
    ⟨closedₛ codeBound_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let env : Env M 2 := ⟨Fin.cases F (fun _ => c),fun _ => F⟩
  have read i b : φ.denote env i b ↔ CodeBound I F c i b := readₛ codeBound_sat_l I ..
  obtain_dep ⟨B,club,close⟩ := closure_for C hw wm reg φ env read (by
    intro i _
    by_cases h : M.mem i J
    · obtain_dep ⟨Q,_,iq⟩ := fn.2.2 i h
      obtainₛ p, part := ⟪c ↾ Q⟫ using I via Z
      have pn := part.isSetFunctionFromTo inj.1 (covered i Q iq)
      obtainₛ V, ran := ⟪ranₛ(p)⟫ via Z, pn
      have vm : M.MemberSubset V μ := fun j m =>
        ((ran j).mp m).elim fun _ e => pn.output_mem_of_pairMember e
      obtain_dep ⟨a,am,qa⟩ := size i Q iq
      obtain_dep ⟨b,bm,vb⟩ := strict_bound C reg vm ⟨a,am,transLE C (range_le C pn ran) qa⟩
      refine ⟨b,bm,?_⟩
      intro P ip T tp j tj
      have same := fn.1.2 i P Q ip iq
      exact vb j ((ran j).mpr ⟨T,(part.2 T j).mpr ⟨same ▸ tp,tj⟩⟩)
    exact ⟨w,wm,fun _ p => (h (fn.input_mem_of_pairMember p)).elim⟩)
  refine ⟨B,club,?_⟩
  intro γ m i Q ig iq T tq j tj
  obtain ⟨lim,all⟩ := close γ m
  obtain_dep ⟨b,bg,h⟩ := all i ig
  exact lim.1.transitive b bg j (h Q iq T tq j tj)

theoremₛ enumerate_family (hw : M.IsOmega w) (wm : M.mem w μ)
    (reg : M.IsRegularCardinal I μ) (sub : M.MemberSubset J μ)
    (fn : M.IsSetFunctionFromTo I F J R)
    (size : ∀ i Q, M.PairMember I i Q F → Below I Q μ) :
    ∃ D B, Sequence I w μ D ∧ Oc_club_d μ B ∧ ∀ γ, M.mem γ B →
      ∀ i Q, M.mem i γ → M.PairMember I i Q F → ∀ T, M.mem T Q → Counted I w μ T →
        ∃ j, M.mem j γ ∧ M.PairMember I j T D := by
  have mo := reg.isCardinal.1
  have inf : M.IsInfiniteCardinal I w μ := ⟨reg.isCardinal,subset_le C (mo.transitive w wm)⟩
  obtainₛ P, ran := ⟪ranₛ(F)⟫ via Z, fn
  obtainₛ B, un := ⟪⋃P⟫ via Z
  have pm := ZF.range_size_l I Z mo (subset_le C sub) fn ran
  obtain_dep ⟨c,inj⟩ := ZFC.infinite_union_l I C hw inf pm un (by
    intro Q m
    obtain_dep ⟨i,iq⟩ := (ran Q).mp m
    obtain_dep ⟨a,am,qa⟩ := size i Q iq
    exact transLE C qa (subset_le C (mo.transitive a am)))
  have covered i Q (h : M.PairMember I i Q F) : M.MemberSubset Q B :=
    fun T m => (un T).mpr ⟨Q,(ran Q).mpr ⟨i,h⟩,m⟩
  obtain_dep ⟨D,seq,read⟩ := decode_sequence C mo wm inj
  obtain_dep ⟨E,club,bound⟩ := code_club C hw wm reg fn size covered inj
  refine ⟨D,E,seq,club,?_⟩
  intro γ ge i Q ig iq T tq count
  obtain_dep ⟨j,_,tj⟩ := inj.1.2.2 T (covered i Q iq T tq)
  exact ⟨j,bound γ ge i Q ig iq T tq j tj,read T j tj count⟩

theoremₛ g_of_pr {ν : M.Domain} (hw : M.IsOmega w) (wm : M.mem w μ)
    (reg : M.IsRegularCardinal I μ) (pr : LocalPr I w μ ν) : ObjectG I w ν μ := by
  obtain_dep ⟨_,_,_,E,P,club,_,rows,early,_⟩ := pr
  obtain_dep ⟨_,fn⟩ := rows.1
  obtain_dep ⟨D,B,seq,hb,all⟩ := enumerate_family C hw wm reg club.1.1 fn
    (fun i Q h => (rows.2.1 i Q h).1)
  obtain_dep ⟨A,ha,acc⟩ := accumulation_club C hw wm reg club
  obtain_dep ⟨K,hk,cut⟩ := oc_inter_club_l I Z hw wm reg ha hb
  refine ⟨D,K,seq,hk,?_⟩
  intro γ gk _ X t
  have gm := hk.1.1 γ gk
  have xm : M.MemberSubset X μ := fun x h => reg.isCardinal.1.transitive γ gm x (t.1 x h)
  obtain ⟨ga,gb⟩ := (cut γ).mp gk
  obtain_dep ⟨i,ig,_,_,Q,iq,T,tq,hit⟩ := early X xm t.2.2 γ gm t.1 t.2.1 (acc γ ga)
  have tab := (rows.2.1 i Q iq).2 T tq
  have im := reg.isCardinal.1.transitive γ gm i ig
  have tm : M.MemberSubset T μ := fun x h => reg.isCardinal.1.transitive i im x (tab.1 x h)
  obtain_dep ⟨j,jg,jt⟩ := all γ gb i Q ig iq T tq ⟨tm,tab.2.1⟩
  exact ⟨j,jg,T,jt,hit⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
