import InfinitaryCombinatorics.InnerModel.Guessing.SelectedRows

/-! # Late coherent traces imply W

The cofinal set is fixed before any countable request. An accumulation
point of the club above that request determines a trace. Even if the
trace is delayed until a later stage, the selected part still receives
a code strictly below the target.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Ideal
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ μ ν L A F D R γ B τ r : M.Domain}

theoremₛ cover_of_ordinal_trace (hw : M.IsOmega w) (one : M.IsHartogsNumber I ν w)
    (co : M.IsOrdinal χ) (mo : M.IsOrdinal μ)
    (series : Sequences I χ ν L) (fn : M.IsSetFunctionFromTo I F μ R)
    (rows : ∀ δ P, M.PairMember I δ P F → PartRow I χ ν L A δ P)
    (gm : M.mem γ μ) (cf : M.IsCofinality I ν γ)
    (early : ∀ δ P, M.mem δ γ → M.PairMember I δ P F → ∀ T, M.mem T P → Counted I w μ T →
      ∃ i, M.mem i γ ∧ M.PairMember I i T D)
    (club : Oc_club_d γ B) (rank : Or_subset_rank_d I B τ r) (tc : M.MemberSubset τ χ)
    (traces : LateTraces I A γ B) : ∃ X, PriorCover I w D γ X := by
  have go := mo.mem gm
  have index := endpoint_of_subset C rank.1 co tc
  obtain_dep ⟨s,ts,seq,unique⟩ := series τ index (club_type_cofinality C club cf rank)
  obtainₛ X, sel := ⟪b ∈ B | Chosen(ν,s,r,b)⟫ via Z using I
  have xg : M.MemberSubset X γ := fun b m => club.1.1 b ((sel b).mp m).1
  obtain_dep ⟨_,cof⟩ := cf.hasCofinalSequence
  have cofinal a (ag : M.mem a γ) : ∃ b, M.mem b γ ∧ M.mem a b ∧ M.mem b X := by
    obtain_dep ⟨b,bb,ab,ch⟩ := selected_cofinal C club go rank seq ag
    exact ⟨b,club.1.1 b bb,ab,(sel b).mpr ⟨bb,ch⟩⟩
  refine ⟨X,xg,⟨?_,cofinal⟩,?_⟩
  · obtain_dep ⟨a,ag⟩ := cof.isLimitOrdinal.2.1
    obtain_dep ⟨b,bg,_,bx⟩ := cofinal a ag
    exact ⟨b,bg,bx⟩
  rintro Y ⟨yx,eq⟩
  have yg : M.MemberSubset Y γ := fun b m => xg b (yx b m)
  have wn := omega_one_gt C hw one
  obtain_dep ⟨a,ag,bound⟩ := (ZF.small_subset_bounded_l I Z cf yg wn (equi_le C eq)).exists_bound
  obtain_dep ⟨β,bg,ab,acc⟩ := acc_between C hw wn cf (club_acc cof.isLimitOrdinal club) ag
  have bo := go.mem bg
  obtain_dep ⟨δ,dg,bd,dl,read⟩ := traces β bg acc
  obtain_dep ⟨Q,_,entry⟩ := fn.2.2 δ (mo.transitive γ gm δ dg)
  obtain_dep ⟨P,dp,all⟩ := (rows δ Q entry).2 dl
  obtain_dep ⟨W,wp,cut⟩ := read P dp
  have wb : M.MemberSubset W β := fun b m => ((cut b).mp m).2
  obtain_dep ⟨σ,p,small⟩ := or_subset_rank_l I Z bo wb
  obtain_dep ⟨j,jt,bj⟩ := rank.2.1.1.1.2.2 β (club.1.2 β bg acc)
  have short : M.mem σ τ := (Jensen.Square.rank_trace Z bo rank small cut bj).symm ▸ jt
  obtainₛ T, part := ⟪b ∈ W | Selected(ν,L,W,τ,b)⟫ via Z using I
  have tb : M.MemberSubset T β := fun b m => wb b ((part b).mp m).1
  have tq := all W wp τ index T (fun b m => bd b (tb b m)) part
  have yt : M.MemberSubset Y T := by
    intro b m
    have lt : M.mem b β := by
      rcases bound b m with e | h
      · exact e.symm ▸ ab
      exact bo.transitive a ab b h
    obtain ⟨bb,ch⟩ := (sel b).mp (yx b m)
    have bw := (cut b).mpr ⟨bb,lt⟩
    exact (part b).mpr ⟨bw,s,σ,p,ts,small,selected_trace C bo rank small cut bw ch⟩
  have tw : M.CardinalLessOrEqual I T w := by
    apply selected_countable C one small short seq
    intro b m
    obtain_dep ⟨_,s',σ',p',pair,other,ch⟩ := (part b).mp m
    have ss := unique s' pair
    have pp := (Jensen.Square.rank_unique Z bo wb other small).2
    subst s' p'
    exact ch
  have et := ZF.equinumerous_of_cardinalLessOrEqual Z I tw
    (transLE C (equi_le C (eq.symm Z I)) (subset_le C yt))
  have tg : M.MemberSubset T γ := fun b m => go.transitive β bg b (tb b m)
  obtain_dep ⟨i,ig,it⟩ := early δ Q dg entry T tq ⟨fun b m => mo.transitive γ gm b (tg b m),et⟩
  exact ⟨i,ig,T,it,tg,yt⟩

theoremₛ cover_of_late_trace (hw : M.IsOmega w) (one : M.IsHartogsNumber I ν w)
    (cc : M.IsCardinal I χ) (mo : M.IsOrdinal μ)
    (series : Sequences I χ ν L) (fn : M.IsSetFunctionFromTo I F μ R)
    (rows : ∀ δ P, M.PairMember I δ P F → PartRow I χ ν L A δ P)
    (gm : M.mem γ μ) (cf : M.IsCofinality I ν γ)
    (early : ∀ δ P, M.mem δ γ → M.PairMember I δ P F → ∀ T, M.mem T P → Counted I w μ T →
      ∃ i, M.mem i γ ∧ M.PairMember I i T D)
    (club : Oc_club_d γ B) (rank : Or_subset_rank_d I B τ r) (tc : M.MemberSubset τ χ)
    (traces : LateTraces I A γ B) : ∃ X, PriorCover I w D γ X :=
  cover_of_ordinal_trace C hw one cc.1 mo series fn rows gm cf early club rank tc traces

/-- The rank bound may be any fixed ordinal ρ between χ and χ⁺.
Using χ to count the selected parts still gives fewer than χ⁺ codes
at every stage. -/
theoremₛ w_of_ordinal_late {ρ : M.Domain} (hw : M.IsOmega w) (wc : M.mem w χ) (cc : M.IsCardinal I χ)
    (next : M.IsHartogsNumber I μ χ) (one : M.IsHartogsNumber I ν w)
    (rm : M.mem ρ μ) (cr : M.MemberSubset χ ρ) (lists : LateLaw I ρ μ ν) : ObjectW I w ν μ := by
  have inf : M.IsInfiniteCardinal I w χ := ⟨cc,subset_le C (cc.1.transitive w wc)⟩
  have reg := ZFC.hartogs_regular_l I C hw inf next
  have cm := (next.2 χ cc.1).mpr (subset_le C (fun _ m => m))
  have wm := next.1.transitive χ cm w wc
  obtain_dep ⟨Γ,A,cg,rows,full⟩ := lists
  obtain_dep ⟨L,series⟩ := sequences C ρ ν
  obtain_dep ⟨_,F,fn,st⟩ := part_rows_at C hw inf
    ((next.2 _ (next.1.mem rm)).mp rm) (subset_le C cr) rows ν L
  obtain_dep ⟨D,E,seq,ce,early⟩ := enumerate_family C hw wm reg (fun _ h => h) fn
    (fun δ Q dq => ⟨ρ,rm,(st δ Q dq).1⟩)
  obtain_dep ⟨K,ck,cap⟩ := oc_inter_club_l I Z hw wm reg cg ce
  refine ⟨D,K,seq,ck,?_⟩
  intro γ gk cf
  obtain ⟨gg,ge⟩ := (cap γ).mp gk
  obtain_dep ⟨B,⟨club,τ,r,rank,tc⟩,traces⟩ := full γ gg cf
  exact cover_of_ordinal_trace C hw one (next.1.mem rm) next.1 series fn st (ck.1.1 γ gk) cf
    (early γ ge) club rank tc traces

theoremₛ w_of_late (hw : M.IsOmega w) (wc : M.mem w χ) (cc : M.IsCardinal I χ)
    (next : M.IsHartogsNumber I μ χ) (one : M.IsHartogsNumber I ν w)
    (lists : LateLaw I χ μ ν) : ObjectW I w ν μ :=
  w_of_ordinal_late C hw wc cc next one ((next.2 χ cc.1).mpr
    (subset_le C (fun _ m => m))) (fun _ h => h) lists

theoremₛ w_of_lists (hw : M.IsOmega w) (wc : M.mem w χ) (cc : M.IsCardinal I χ)
    (next : M.IsHartogsNumber I μ χ) (one : M.IsHartogsNumber I ν w)
    (lists : ListLaw I χ μ ν) : ObjectW I w ν μ := by
  have inf : M.IsInfiniteCardinal I w χ := ⟨cc,subset_le C (cc.1.transitive w wc)⟩
  exact w_of_late C hw wc cc next one
    (lists.late (ZFC.hartogs_regular_l I C hw inf next).isLimitOrdinal)

end InfinitaryCombinatorics.DoddJensen.Guessing
