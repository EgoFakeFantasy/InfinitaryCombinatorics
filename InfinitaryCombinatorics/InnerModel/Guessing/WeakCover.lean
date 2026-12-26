import InfinitaryCombinatorics.InnerModel.Guessing.Requests
import InfinitaryCombinatorics.InnerModel.Guessing.Equivalence

/-! # W implies G from the local meeting hypothesis

One row for index i handles all the function tests on the ith covering
set. The enumeration club assigns early indices to all infinite entries
of all earlier rows simultaneously.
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

set_predicate TaggedBound / taggedBound_m (w μ G T t V) in M using I :=
  ⟪V ⊆ μ ∧ Formula.satisfies_cardinalLessOrEqual_iff(V,w) ∧
    ∀ b ∈ T, ∀ z ∈ μ, Tagged(G,t,b,z) → z ∈ V⟫

set_predicate WeakRow / weakRow_m (w χ μ G H D i Q) in M using I :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(Q,χ) ∧
    ∀ T, Formula.satisfies_orderedPairMem_iff(i,T,D) →
      ∀ t ∈ H, ∃ V ∈ Q, TaggedBound(w,μ,G,T,t,V)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w μ ν χ G H D : M.Domain}

theoremₛ weak_rows (hw : M.IsOmega w) (co : M.IsOrdinal χ)
    (inj : Injections I χ μ G) (tests : FunctionTests I w ν χ H)
    (seq : Sequence I w μ D) :
    ∃ R F, M.IsSetFunctionFromTo I F μ R ∧
      ∀ i Q, M.PairMember I i Q F → WeakRow I w χ μ G H D i Q := by
  let φ : BinarySchema 6 := ⟨closedₛ weakRow_m
    (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let env := (⟨fun _ => w,fun _ => w⟩ : Env M 1).push χ |>.push μ |>.push G |>.push H |>.push D
  have read i Q : φ.denote env i Q ↔ WeakRow I w χ μ G H D i Q := readₛ weakRow_sat_l I Z.1 ..
  apply choose_graph C φ env read
  intro i im
  obtain_dep ⟨_,fn⟩ := seq.1
  obtain_dep ⟨T,_,it⟩ := fn.2.2 i im
  obtain ⟨tm,tw⟩ := seq.2 i T it
  let ψ : BinarySchema 4 := ⟨closedₛ taggedBound_m
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ := (⟨fun _ => w,fun _ => w⟩ : Env M 1).push μ |>.push G |>.push T
  have val t V : ψ.denote ρ t V ↔ TaggedBound I w μ G T t V := readₛ taggedBound_sat_l I Z.1 ..
  obtain_dep ⟨Q,qc,_,all⟩ := choose_range C ψ ρ val co tests.1 (by
    intro t th
    obtain_dep ⟨U,uw,cov⟩ := tagged_union C hw inj (tests.2.1 t th) tm (equi_le C tw)
    obtainₛ V, cut := ⟪z ∈ U | z ∈ μ⟫ via Z
    have vu : M.MemberSubset V U := fun z m => ((cut z).mp m).1
    exact ⟨V,fun z m => ((cut z).mp m).2,transLE C (subset_le C vu) uw,
      fun b bt z zm tag => (cut z).mpr ⟨cov b bt z tag,zm⟩⟩)
  refine ⟨Q,qc,?_⟩
  intro U iu
  exact (fn.1.2 i T U it iu) ▸ all

theoremₛ g_of_w (hw : M.IsOmega w) (wc : M.mem w χ) (cc : M.IsCardinal I χ)
    (next : M.IsHartogsNumber I μ χ) (one : M.IsHartogsNumber I ν w)
    (meet : HasMeeting I w ν χ) (weak : ObjectW I w ν μ) : ObjectG I w ν μ := by
  have ci : M.IsInfiniteCardinal I w χ := ⟨cc,subset_le C (cc.1.transitive w wc)⟩
  have reg := ZFC.hartogs_regular_l I C hw ci next
  have cm := (next.2 χ cc.1).mpr (subset_le C (fun _ m => m))
  have wm := next.1.transitive χ cm w wc
  obtain_dep ⟨D,E,seq,club,cover⟩ := weak
  obtain_dep ⟨G,inj⟩ := injections C next
  obtain_dep ⟨H,tests⟩ := function_tests C hw ci one meet
  obtain_dep ⟨_,F,fn,rows⟩ := weak_rows C hw cc.1 inj tests seq
  obtain_dep ⟨d,B,ds,cl,early⟩ := enumerate_family C hw wm reg (fun _ m => m) fn
    (fun i Q iq => ⟨χ,cm,(rows i Q iq).1⟩)
  obtain_dep ⟨K,ck,cap⟩ := oc_inter_club_l I Z hw wm reg club cl
  refine ⟨d,K,ds,ck,?_⟩
  intro γ gk cof X test
  have gm := ck.1.1 γ gk
  obtain ⟨ge,gb⟩ := (cap γ).mp gk
  obtain_dep ⟨A,cov⟩ := cover γ ge cof
  obtain_dep ⟨i,ig,T,it,t,th,Y,yx,ey,tags⟩ := request C hw next.1 gm inj tests cov test
  obtain_dep ⟨Q,_,iq⟩ := fn.2.2 i (next.1.transitive γ gm i ig)
  obtain_dep ⟨V,vq,vm,vw,all⟩ := (rows i Q iq).2 T it t th
  have yv : M.MemberSubset Y V := by
    intro z m
    obtain_dep ⟨b,bt,tag⟩ := tags z m
    exact all b bt z (next.1.transitive γ gm z (test.1 z (yx z m))) tag
  have wy := equi_le C (ey.symm Z I)
  have ev := ZF.equinumerous_of_cardinalLessOrEqual Z I vw (transLE C wy (subset_le C yv))
  obtain_dep ⟨j,jg,jv⟩ := early γ gb i Q ig iq V vq ⟨vm,ev⟩
  exact ⟨j,jg,V,jv,hit_of_piece C vw yx yv wy⟩

theoremₛ pr_of_w (hw : M.IsOmega w) (wc : M.mem w χ) (cc : M.IsCardinal I χ)
    (next : M.IsHartogsNumber I μ χ) (one : M.IsHartogsNumber I ν w)
    (meet : HasMeeting I w ν χ) (weak : ObjectW I w ν μ) : LocalPr I w μ ν :=
  pr_of_g C hw wc cc next one meet (g_of_w C hw wc cc next one meet weak)

end InfinitaryCombinatorics.DoddJensen.Guessing
