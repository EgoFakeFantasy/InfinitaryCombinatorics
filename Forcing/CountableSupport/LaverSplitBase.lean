import LaverGuardClub

/-! A single club for every splitter, compatible with YesMetaZFC's lifted hull. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Laver
open YesMetaZFC.SetTheory.Descriptive Miller
variable {ω S A T B R p q r t s v u x D : M.Domain}
local_alias "order" => TreeFactor.TreeOrder_d (M := M) test ω A T S
local_alias "aux" => Miller.Poset_d pairs ω B R S
variable {X Y F J Q K L C W H E c a b i j k n l d f g h z y o P w : M.Domain}

variable {N U G : M.Domain}

open YesMetaZFC.SetTheory.Internal YesMetaZFC.SetTheory.ZFC

variable (M : Structure.{u}) in
set_predicate Chart_d / chart_m (ω A H) in M :=
  ⟪∀ y ∈ H, ∃ n ∈ ω, ∃ d ∈ A, kpair_sat_l(y,n,d)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate SplitBase_d / splitBase_m (ω A T C) in M using I :=
  ⟪∃ U, A ⊆ U ∧ (∀ D, D ⊆ A → D ∈ U) ∧
    (∀ H, chart_sat_l(ω,A,H) → H ∈ U) ∧ cc_club_sat_l(ω,U,C) ∧
    ∀ N ∈ C, ∀ X, (∀ Y ∈ N, infiniteReal_sat_l(ω,Y) → split_sat_l(ω,Y,X)) →
      ∀ p ∈ N, p ∈ A → ∃ q, below_sat_l(A,T,A,q,p) ∧
        mstr_sat_l(A,T,A,N,q) ∧ guard_sat_l(ω,A,N,X,q)⟫

/-- The base is chosen before N and X. It contains every dense
subset and every table of positive decisions of a real name. -/
theoremₛ split_base (hw : M.IsOmega ω) (pos : order) :
    ∃ C, SplitBase_d pairs ω A T C := by
  obtainₛ W,prod := ⟪ω × A⟫ using pairs
  obtainₛ P,pow := ⟪𝒫(A)⟫
  obtainₛ Q,pw := ⟪𝒫(W)⟫
  obtainₛ L,pn := ⟪𝒫(ω)⟫
  obtainₛ D,un := ⟪A ∪ P⟫
  obtainₛ E,un' := ⟪Q ∪ L⟫
  obtainₛ U,all := ⟪D ∪ E⟫
  have inc : M.MemberSubset A U := fun p h => (all p).mpr (.inl ((un p).mpr (.inl h)))
  obtain_dep ⟨C,hc,f⟩ := guard_club Z hw pos inc
    (fun Y h => (all Y).mpr (.inr ((un' Y).mpr (.inr ((pn Y).mpr h)))))
  refine ⟨C,U,inc,fun Y h => (all Y).mpr (.inl ((un Y).mpr (.inr ((pow Y).mpr h)))),
    fun H h => (all H).mpr (.inr ((un' H).mpr (.inl ((pw H).mpr ?_)))),hc,?_⟩
  · exact fun y hy => (prod y).mpr (h y hy)
  intro N hn X cuts p hp ha
  have small := (hc.members N hn).2
  exact guard_master Z hw pos small (f N hn).1 small (f N hn).2 cuts ha hp

theoremₛ guard_sub (guard : Guard_d M ω A N X p) (inc : M.MemberSubset K N) :
    Guard_d M ω A K X p := by
  obtain_dep ⟨Y,law,left,right⟩ := guard
  exact ⟨Y,law,fun H h => left H (inc H h),fun H h => right H (inc H h)⟩

/-- Apply the base to the actual lifted hull of the proper iteration.
No choice closure of this hull is needed as an additional hypothesis. -/
theoremₛ guard_hull {χ I} (hull : Hsub_d pairs ω χ I N)
    (wn : M.mem ω N) (cn : M.mem C N) (good : SplitBase_d pairs ω A T C)
    (cuts : ∀ Y, M.mem Y N → InfiniteReal_d M ω Y → Split_d M ω Y X)
    (hp : M.mem p A) (pn : M.mem p N) :
    ∃ q, Below_d M A T A q p ∧ Mstr_d M A T A N q ∧
      ∀ K, (∀ H, M.mem H K → M.mem H N ∧ Chart_d M ω A H) → Guard_d M ω A K X q := by
  obtain_dep ⟨U,inc,sub,charts,club,make⟩ := good
  obtain_dep ⟨hw,reg,lt,hh,size,_,_,_,_,model,elem,el⟩ := hull
  obtainₛ L,cut := ⟪y ∈ N | y ∈ U⟫
  have lc := selem_club_mem_l Z hw reg lt hh model elem el wn cn size club cut
  obtain_dep ⟨q,qp,master,guard⟩ := make L lc X
    (fun Y h => cuts Y ((cut Y).mp h).1) p ((cut p).mpr ⟨pn,inc p hp⟩) hp
  refine ⟨q,qp,⟨master.1,master.2.1,?_⟩,fun K small => guard_sub guard
    (fun H h => (cut H).mpr ⟨(small H h).1,charts H (small H h).2⟩)⟩
  intro D dn dense r hr
  have dl := (cut D).mpr ⟨dn,sub D (fun d hd => (dense.1 d hd).1)⟩
  obtain_dep ⟨d,hd,hl,cmp⟩ := master.2.2 D dl dense r hr
  exact ⟨d,hd,((cut d).mp hl).1,cmp⟩

end Laver
end InfinitaryCombinatorics.CountableSupport
