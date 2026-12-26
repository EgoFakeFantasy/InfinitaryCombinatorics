import InfinitaryCombinatorics.InnerModel.Guessing.Enumeration

/-! # The local equivalence of G and Pr

Close under the countable entries of G. At a target of uncountable
cofinality each earlier entry is bounded, so it occurs in a stage below
that target. The small meeting family supplies all interval hits.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Ideal

variable (I : kpair_convention_l.Interpretation M) in
set_predicate GStage / gStage_m (w ν χ D β Q) in M using I :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(Q,χ) ∧ Covers(w,ν,β,Q) ∧
    ∀ i ∈ β, ∀ T, Formula.satisfies_orderedPairMem_iff(i,T,D) → T ⊆ β → T ∈ Q⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w ν χ μ D : M.Domain}

theoremₛ g_stages (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w χ)
    (next : M.IsHartogsNumber I μ χ) (meet : HasMeeting I w ν χ)
    (seq : Sequence I w μ D) :
    ∃ R F, M.IsSetFunctionFromTo I F μ R ∧
      ∀ β Q, M.PairMember I β Q F → GStage I w ν χ D β Q := by
  let φ : BinarySchema 4 := ⟨closedₛ gStage_m
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let env := (⟨fun _ => w,fun _ => w⟩ : Env M 1).push ν |>.push χ |>.push D
  have read β Q : φ.denote env β Q ↔ GStage I w ν χ D β Q := readₛ gStage_sat_l I Z.1 ..
  obtain_dep ⟨_,fn⟩ := seq.1
  apply choose_graph C φ env read
  intro β bm
  have bc := (next.2 β (next.1.mem bm)).mp bm
  obtain_dep ⟨P,pc,cov⟩ := pull_hits C inf.1.1 bc meet
  obtainₛ f, part := ⟪D ↾ β⟫ using I via Z
  have ff := part.isSetFunctionFromTo fn (next.1.transitive β bm)
  obtainₛ U, ran := ⟪ranₛ(f)⟫ via Z, ff
  obtainₛ A, cut := ⟪T ∈ U | T ⊆ β⟫ via Z
  have au : M.MemberSubset A U := fun T m => ((cut T).mp m).1
  have ac := transLE C (subset_le C au) (ZF.range_size_l I Z inf.1.1 bc ff ran)
  obtainₛ Q, un := ⟪P ∪ A⟫ via Z
  refine ⟨Q,ZF.infinite_union_two_l I Z hw inf pc ac un,⟨?_,?_⟩,?_⟩
  · intro T m
    rcases (un T).mp m with tp | ta
    · exact cov.1 T tp
    obtain ⟨tu,tb⟩ := (cut T).mp ta
    obtain_dep ⟨i,it⟩ := (ran T).mp tu
    exact ⟨tb,equi_le C (seq.2 i T ((part.2 _ _).mp it).2).2⟩
  · intro X sub large
    obtain_dep ⟨T,tp,hit⟩ := cov.2 X sub large
    exact ⟨T,(un T).mpr (.inl tp),hit⟩
  intro i ib T it sub
  exact (un T).mpr (.inr ((cut T).mpr ⟨(ran T).mpr ⟨i,(part.2 _ _).mpr ⟨ib,it⟩⟩,sub⟩))

theoremₛ pr_of_g (hw : M.IsOmega w) (wc : M.mem w χ) (cc : M.IsCardinal I χ)
    (next : M.IsHartogsNumber I μ χ) (one : M.IsHartogsNumber I ν w)
    (meet : HasMeeting I w ν χ) (guess : ObjectG I w ν μ) : LocalPr I w μ ν := by
  have ic : M.IsInfiniteCardinal I w χ := ⟨cc,subset_le C (cc.1.transitive w wc)⟩
  have reg := ZFC.hartogs_regular_l I C hw ic next
  have rn := ZFC.hartogs_regular_l I C hw (omega_le C hw) one
  have wn := omega_one_gt C hw one
  have cn := rn.isCardinal
  have inn : M.IsInfiniteCardinal I w ν := ⟨cn,subset_le C (cn.1.transitive w wn)⟩
  have cm := (next.2 χ cc.1).mpr (subset_le C (fun _ h => h))
  have nm := (next.2 ν cn.1).mpr (subset_le C (one_le C wc cc one))
  have wm := next.1.transitive χ cm w wc
  obtain_dep ⟨D,B,seq,bc,hit⟩ := guess
  obtain_dep ⟨_,fn⟩ := seq.1
  obtain_dep ⟨U,uc,close⟩ := closed_on_graph C hw wm reg fn (fun i T it =>
    ⟨(seq.2 i T it).1,w,wm,equi_le C (seq.2 i T it).2⟩)
  obtain_dep ⟨A,ac,ab⟩ := oc_inter_club_l I Z hw wm reg bc uc
  obtain_dep ⟨T,tc,tail'⟩ := oc_tail_club_l k reg.isLimitOrdinal cm
  obtain_dep ⟨E₀,club₀,mul⟩ := multiples_club C hw
    (show M.IsUncountableCardinal I w μ from ⟨reg.isCardinal,wm⟩)
  obtain_dep ⟨V,vc,ve⟩ := oc_inter_club_l I Z hw wm reg club₀ tc
  obtain_dep ⟨E,club,cap⟩ := oc_inter_club_l I Z hw wm reg vc ac
  have left j (h : M.mem j E) := (ve j).mp ((cap j).mp h).1
  obtain_dep ⟨_,F,ff,stage⟩ := g_stages C hw ic next meet seq
  refine assemble C hw inn reg.isCardinal nm (θ := ν) (fun _ h => h) rn wn club
    (fun j h => mul j (left j h).1) ff ?_ (fun x Q h => (stage x Q h).2.1) ?_
  · intro j je x Q p _
    have cj := ((tail' j).mp (left j je).2).2
    exact transLE C (stage x Q p).1
      (subset_le C ((next.1.mem (club.1.1 j je)).transitive χ cj))
  intro X _ ty γ gm xg acc ea cf
  have go := next.1.mem gm
  obtain ⟨gb,gu⟩ := (ab γ).mp ((cap γ).mp (club.1.2 γ gm ea)).2
  obtain_dep ⟨i,ig,Y,iy,met⟩ := hit γ gb cf X ⟨xg,acc,ty⟩
  have yg := close γ gu i Y ig iy
  obtain_dep ⟨a,ag,bound⟩ := (ZF.small_subset_bounded_l I Z cf yg wn
    (equi_le C (seq.2 i Y iy).2)).exists_bound
  obtain_dep ⟨β,bg,ab',ib,_⟩ := above_two C go ea ag ig
  obtain_dep ⟨Q,_,bq⟩ := ff.2.2 β (next.1.transitive γ gm β bg)
  refine ⟨β,bg,Q,bq,Y,(stage β Q bq).2.2 i ib Y iy ?_,met⟩
  intro y m
  rcases bound y m with e | h
  · exact e.symm ▸ ab'
  exact (go.mem bg).transitive a ab' y h

theoremₛ object_g_iff_pr (hw : M.IsOmega w) (wc : M.mem w χ) (cc : M.IsCardinal I χ)
    (next : M.IsHartogsNumber I μ χ) (one : M.IsHartogsNumber I ν w)
    (meet : HasMeeting I w ν χ) : ObjectG I w ν μ ↔ LocalPr I w μ ν := by
  have ic : M.IsInfiniteCardinal I w χ := ⟨cc,subset_le C (cc.1.transitive w wc)⟩
  have reg := ZFC.hartogs_regular_l I C hw ic next
  have cm := (next.2 χ cc.1).mpr (subset_le C (fun _ h => h))
  exact ⟨pr_of_g C hw wc cc next one meet,g_of_pr C hw (next.1.transitive χ cm w wc) reg⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
