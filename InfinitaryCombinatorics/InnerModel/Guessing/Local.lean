import InfinitaryCombinatorics.InnerModel.Guessing.Early
import InfinitaryCombinatorics.InnerModel.Guessing.Global
import InfinitaryCombinatorics.InnerModel.Lists.Regular

/-! # Guessing at χ⁺ from short coherent lists and a meeting family

A club of target points and late traces suffice. Intersect the club of
multiples with the prescribed club before assembling the final rows.
The coherent-list and regular cases follow without a second construction.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Ideal
section
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ μ ν : M.Domain}

theoremₛ one_le (wc : M.mem w χ) (cc : M.IsCardinal I χ) (one : M.IsHartogsNumber I ν w) :
    M.MemberSubset ν χ := by
  rcases KP.ordinal_trichotomy_l k one.1 cc.1 with e | h | h
  · exact e ▸ fun _ m => m
  · exact cc.1.transitive ν h
  exact (ZF.cardinal_not_le_member_l I Z cc wc ((one.2 χ cc.1).mp h)).elim

theoremₛ pr_of_late (hw : M.IsOmega w) (wc : M.mem w χ) (cc : M.IsCardinal I χ)
    (next : M.IsHartogsNumber I μ χ) (one : M.IsHartogsNumber I ν w)
    (meet : HasMeeting I w ν χ) (lists : LateLaw I χ μ ν) :
    LocalPr I w μ ν := by
  have ic : M.IsInfiniteCardinal I w χ := ⟨cc,subset_le C (cc.1.transitive w wc)⟩
  have reg := ZFC.hartogs_regular_l I C hw ic next
  have rn := ZFC.hartogs_regular_l I C hw (omega_le C hw) one
  have wn := omega_one_gt C hw one
  have cn := rn.isCardinal
  have inn : M.IsInfiniteCardinal I w ν := ⟨cn,subset_le C (cn.1.transitive w wn)⟩
  have cm := (next.2 χ cc.1).mpr (subset_le C (fun _ h => h))
  have nm := (next.2 ν cn.1).mpr (subset_le C (one_le C wc cc one))
  have wm := next.1.transitive χ cm w wc
  obtain_dep ⟨E₀,club₀,mul⟩ := multiples_club C hw
    (show M.IsUncountableCardinal I w μ from ⟨reg.isCardinal,wm⟩)
  obtain_dep ⟨D,tail',tailSpec⟩ := oc_tail_club_l k reg.isLimitOrdinal cm
  obtain_dep ⟨Γ,A,cg,rows,full⟩ := lists
  obtain_dep ⟨J,cj0,both⟩ := oc_inter_club_l I Z hw wm reg club₀ tail'
  obtain_dep ⟨E,club,cap⟩ := oc_inter_club_l I Z hw wm reg cj0 cg
  obtain_dep ⟨G,inj⟩ := injections C next
  obtain_dep ⟨L,series⟩ := sequences C χ ν
  obtain_dep ⟨H,tests⟩ := function_tests C hw ic one meet
  obtain_dep ⟨R,F,fn,stage⟩ := stages_of_widths C hw ic next meet tests.1 rows G L
  refine assemble C hw inn reg.isCardinal nm (θ := ν) (fun _ h => h) rn wn club
    (fun j h => mul j ((both j).mp ((cap j).mp h).1).1) fn ?_ (fun x Q h => (stage x Q h).2.1) ?_
  · intro j je x Q p _
    have cj := ((tailSpec j).mp ((both j).mp ((cap j).mp je).1).2).2
    exact transLE C (stage x Q p).1
      (subset_le C ((next.1.mem (club.1.1 j je)).transitive χ cj))
  intro X _ ty γ gm xg _ acc cf
  have gg := ((cap γ).mp (club.1.2 γ gm acc)).2
  obtain_dep ⟨B,⟨cl,τ,r,rank,tc⟩,traces⟩ := full γ gg cf
  exact early_of_late_trace C hw one cc next.1 inj series tests fn stage gm cf cl
    rank tc traces xg ty

theoremₛ pr_of_lists (hw : M.IsOmega w) (wc : M.mem w χ) (cc : M.IsCardinal I χ)
    (next : M.IsHartogsNumber I μ χ) (one : M.IsHartogsNumber I ν w)
    (meet : HasMeeting I w ν χ) (lists : ListLaw I χ μ ν) :
    LocalPr I w μ ν := by
  have ic : M.IsInfiniteCardinal I w χ := ⟨cc,subset_le C (cc.1.transitive w wc)⟩
  exact pr_of_late C hw wc cc next one meet (lists.late
    (ZFC.hartogs_regular_l I C hw ic next).isLimitOrdinal)

theoremₛ pr_of_regular (hw : M.IsOmega w) (wc : M.mem w χ) (reg : M.IsRegularCardinal I χ)
    (next : M.IsHartogsNumber I μ χ) (one : M.IsHartogsNumber I ν w)
    (nc : M.mem ν χ) (meet : HasMeeting I w ν χ) :
    LocalPr I w μ ν := by
  have wn := one.1.transitive w (omega_one_gt C hw one)
  exact pr_of_lists C hw wc reg.isCardinal next one meet (regular_lists C hw wc reg next wn nc)

end

end InfinitaryCombinatorics.DoddJensen.Guessing
