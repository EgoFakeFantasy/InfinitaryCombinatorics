import ReapingSentence
import YesMetaZFC.SetTheory.Combinatorics.PseudointersectionNumber

/-! Splitting in the common sentence language and in YesMetaZFC.
Internal nonfiniteness on ω is equivalent to being unbounded in ω.
All intersections and relative complements are internal sets. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics
open YesMetaZFC.SetTheory.Combinatorics
variable {w X Y P N F p h s k b d α γ : M.Domain}

theoremₛ infinite_iff (hw : M.IsOmega w) (sub : M.MemberSubset X w) :
    ¬ Finite_d pairs w X ↔ ∀ n, M.mem n w → ∃ x, M.mem x X ∧ M.mem n x := by
  rw [fe_fin_iff_bound_l pairs zf hw sub]
  constructor
  · intro inf n hn
    apply Classical.byContradiction
    intro no
    obtain_dep ⟨l,sl,hl⟩ := hw.1.2 n hn
    apply inf
    refine ⟨l,hl,fun x hx => (sl x).mpr ?_⟩
    rcases (hw.isOrdinal kp).wellOrder.linear.compare x (sub x hx) n hn with e | lt | gt
    · exact .inr e
    · exact .inl lt
    exact (no ⟨x,hx,gt⟩).elim
  rintro inf ⟨n,hn,bound⟩
  obtain_dep ⟨x,hx,nx⟩ := inf n hn
  exact KP.mem_irrefl_d kp x (((hw.isOrdinal kp).mem (sub x hx)).transitive n nx x (bound x hx))

theoremₛ split_iff (hw : M.IsOmega w) (sub : M.MemberSubset X w) (Y : M.Domain) :
    Sp_split_d pairs w X Y ↔ Split_d M w X Y := by
  obtainₛ A,inter := ⟪x ∈ X | x ∈ Y⟫
  obtainₛ B,diff := ⟪x ∈ X | x ∉ Y⟫
  have a : M.MemberSubset A w := fun x hx => sub x ((inter x).mp hx).1
  have b : M.MemberSubset B w := fun x hx => sub x ((diff x).mp hx).1
  unfold Sp_split_d
  rw [fe_orth_iff_inter_l pairs zf inter,fe_subset_iff_diff_l pairs zf diff,
    infinite_iff Z hw a,infinite_iff Z hw b]
  constructor
  · rintro ⟨ha,hb⟩ n hn
    obtain_dep ⟨x,hx,nx⟩ := ha n hn
    obtain_dep ⟨y,hy,ny⟩ := hb n hn
    exact ⟨⟨x,((inter x).mp hx).1,nx,((inter x).mp hx).2⟩,
      y,((diff y).mp hy).1,ny,((diff y).mp hy).2⟩
  intro cut
  constructor
  · intro n hn
    obtain_dep ⟨x,hx,nx,xy⟩ := (cut n hn).1
    exact ⟨x,(inter x).mpr ⟨hx,xy⟩,nx⟩
  intro n hn
  obtain_dep ⟨x,hx,nx,xy⟩ := (cut n hn).2
  exact ⟨x,(diff x).mpr ⟨hx,xy⟩,nx⟩

theoremₛ splitting_iff (hw : M.IsOmega w) (power : M.IsPowerSetOf P w) (F : M.Domain) :
    SplittingFamily M w F ↔ M.MemberSubset F P ∧ Sp_family_d pairs w F := by
  constructor
  · rintro ⟨sub,hit⟩
    refine ⟨fun x hx => (power x).mpr (sub x hx),fun y hy inf => ?_⟩
    obtain_dep ⟨x,hx,cut⟩ := hit y hy ((infinite_iff Z hw hy).mp inf)
    exact ⟨x,hx,(split_iff Z hw hy x).mpr cut⟩
  rintro ⟨sub,hit⟩
  refine ⟨fun x hx => (power x).mp (sub x hx),fun y hy inf => ?_⟩
  obtain_dep ⟨x,hx,cut⟩ := hit y hy ((infinite_iff Z hw hy).mpr inf)
  exact ⟨x,hx,(split_iff Z hw hy x).mp cut⟩

theoremₛ split_number (hw : M.IsOmega w) (power : M.IsPowerSetOf P w) (s : M.Domain) :
    Values.SplitLeast_d pairs w s ↔ M.IsCardinal pairs s ∧ Sp_s_d pairs w P s := by
  rw [(Values.read_least pairs w s).2.2]
  constructor
  · rintro ⟨card,⟨F,cap,spl⟩,low⟩
    obtain ⟨sub,hit⟩ := (splitting_iff Z hw power F).mp spl
    refine ⟨card,⟨F,sub,hit,cap⟩,?_⟩
    rintro a lt ⟨A,ap,cut,small⟩
    exact low a lt A small ((splitting_iff Z hw power A).mpr ⟨ap,cut⟩)
  rintro ⟨card,⟨F,sub,hit,cap⟩,low⟩
  refine ⟨card,⟨F,cap,(splitting_iff Z hw power F).mpr ⟨sub,hit⟩⟩,?_⟩
  intro a lt A small cut
  obtain ⟨ap,split⟩ := (splitting_iff Z hw power A).mp cut
  exact low a lt ⟨A,ap,split,small⟩

end Characteristics

end InfinitaryCombinatorics.CountableSupport
