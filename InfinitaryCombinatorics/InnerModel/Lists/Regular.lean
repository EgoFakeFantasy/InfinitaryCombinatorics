import InfinitaryCombinatorics.InnerModel.Lists.Candidates
import InfinitaryCombinatorics.InnerModel.Lists.Countable

/-! # Coherent lists at successors of regular cardinals in ZFC

Use the filtration and candidate recursion of YesMetaZFC, with one
internal choice of a full sequence at each index. At a target point
of uncountable cofinality, take one index in its readiness club.
All accumulation traces refer to this same candidate sequence.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}}


variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ μ ν T G R z : M.Domain}

theoremₛ candidate_sequences (hw : M.IsOmega w) (ν : M.Domain) (om : M.IsOrdinal μ)
    (tt : Oc_small_ordinals_d I χ μ T)
    (gf : M.IsSetFunctionFromTo I G μ R) (gd : ∀ γ S, M.PairMember I γ S G →
      Oc_shelah_series_d I χ z γ S) :
    ∃ A D, M.IsSetFunctionFromTo I D χ A ∧
      ∀ i H, M.PairMember I i H D → Oc_shelah_candidate_d I w ν μ T G i H := by
  let φ : BinarySchema 5 := ⟨closedₛ oc_shelah_candidate_m (𝒞 := kpair_convention_l)
    (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ := (⟨fun _ => w,fun _ => w⟩ : Env M 1).push ν |>.push μ |>.push T |>.push G
  have read i H : φ.denote ρ i H ↔ Oc_shelah_candidate_d I w ν μ T G i H :=
    readₛ oc_shelah_candidate_sat_l I Z.1 ..
  obtain_dep ⟨A,D,df,pick⟩ := ZFC.collect_choice_l I C φ ρ χ (by
    intro i ic
    obtain_dep ⟨H,h⟩ := oc_shelah_candidates_l I Z (χ := ν) hw om ic tt gf gd
    exact ⟨H,(read _ _).mpr h⟩)
  exact ⟨A,D,df,fun i H ih => (read i H).mp (pick i H ih)⟩

theoremₛ regular_lists (hw : M.IsOmega w) (wc : M.mem w χ)
    (reg : M.IsRegularCardinal I χ) (next : M.IsHartogsNumber I μ χ)
    (wn : M.MemberSubset w ν) (nc : M.mem ν χ) : ListLaw I χ μ ν := by
  obtain_dep ⟨T,tt⟩ := oc_small_ordinals_l I Z χ μ
  obtain_dep ⟨R,G,gf,gd⟩ := oc_shelah_filtration_table_l I C (z := w) hw wc reg next
  obtain_dep ⟨A,D,df,pick⟩ := candidate_sequences C hw ν next.1 tt gf gd
  apply lists_from_candidates C next.1 df (fun i H ih => (pick i H ih).1)
  intro γ gm cf
  have no := cf.isCardinal.1
  by_cases eq : w = ν
  · subst ν
    obtain_dep ⟨B,short,none⟩ := omega_short C hw wc reg.isCardinal cf
    exact ⟨B,short,fun β bg acc => (none β bg acc).elim⟩
  have wv : M.mem w ν := by
    rcases KP.ordinal_trichotomy_l k (hw.isOrdinal k) no with h | h | h
    · exact (eq h).elim
    · exact h
    · exact (KP.mem_irrefl_d k ν (wn ν h)).elim
  have gt := (tt γ).mpr ⟨gm,(oc_short_limit_cf_l I C reg.isCardinal.1 cf).mpr nc⟩
  obtain_dep ⟨_,seq⟩ := cf.hasCofinalSequence
  obtain_dep ⟨E,club,ready⟩ :=
    oc_shelah_ready_l I C hw wc reg next tt gf gd γ gt seq.isLimitOrdinal
  obtain_dep ⟨i,ie,ci⟩ := oc_club_cf_member_l I C reg (cf.isRegularCardinal Z I) nc club
  have ic := club.1.1 i ie
  obtain_dep ⟨H,_,ih⟩ := df.2.2 i ic
  have cand := pick i H ih
  obtain_dep ⟨B,gb⟩ := (cand.2.1 γ).mp gm
  obtain_dep ⟨good,direct⟩ := ready i ie ν wv ci H cand B gb
  obtain_dep ⟨S,_,gs⟩ := gf.2.2 γ gm
  have series := gd γ S gs
  obtain_dep ⟨U,iu⟩ := (series.1.2.1 i).mp ic
  have short := direct_short C hw wc reg.isCardinal (next.1.mem gm) series iu
    (direct S U gs iu) good.1
  refine ⟨B,short,fun β bg acc => ?_⟩
  obtain_dep ⟨W,bw,cl,cut⟩ := good.2 β bg acc
  exact ⟨W,cl,cut,i,H,ih,bw⟩

theoremₛ regularLists_derives : Derives ZFC regularLists := by
  apply Jensen.of_models (.zf .extensionality)
  intro N h
  apply (regularLists_iff (ZFC.models_zf_l h)).mpr
  exact fun _ _ _ _ hw wc reg next wn nc => regular_lists h hw wc reg next wn nc

end InfinitaryCombinatorics.DoddJensen.Guessing
