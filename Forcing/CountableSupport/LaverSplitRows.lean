import LaverSplitBase
import SplitHull
import MillerOmegaSplit

/-! Single-step preservation of every old ω-splitting family by Laver forcing. -/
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

variable (M : Structure.{u}) in
set_predicate Slice_d / slice_m (ω A H j F) in M :=
  ⟪chart_sat_l(ω,A,F) ∧ ∀ n d, entry_sat_l(n,d,F) ↔ n ∈ ω ∧ d ∈ A ∧
    ∃ a, kpair_sat_l(a,j,n) ∧ entry_sat_l(a,d,H)⟫

include Z in
theoremₛ slice_exists (ω A H j : M.Domain) : ∃ F, Slice_d M ω A H j F := by
  obtainₛ W,prod := ⟪ω × A⟫ using pairs
  obtainₛ F,cut := ⟪y ∈ W | ∃ n d a, kpair_sat_l(y,n,d) ∧
    kpair_sat_l(a,j,n) ∧ entry_sat_l(a,d,H)⟫
  refine ⟨F,fun y hy => (prod y).mp ((cut y).mp hy).1,?_⟩
  intro n d
  constructor
  · rintro ⟨y,pair,hy⟩
    obtain_dep ⟨mem,i,q,a,code,k,m⟩ := (cut y).mp hy
    obtain_dep ⟨l,hl,r,hr,key⟩ := (prod y).mp mem
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M code pair
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key pair
    exact ⟨hl,hr,a,k,m⟩
  rintro ⟨hn,hd,a,k,m⟩
  obtain_dep ⟨y,pair⟩ := (pairs).total n d
  exact ⟨y,pair,(cut y).mpr ⟨(prod y).mpr ⟨n,hn,d,hd,pair⟩,n,d,a,pair,k,m⟩⟩

theoremₛ slice_mark (read : Slice_d M ω A H j F) (hn : M.mem n ω) :
    Marks_d M A F n q ↔ RowMark_d M A H j n q := by
  constructor
  · rintro ⟨d,hd,qd,e⟩
    exact ⟨d,hd,qd,((read.2 n d).mp e).2.2⟩
  rintro ⟨d,hd,qd,e⟩
  exact ⟨d,hd,qd,(read.2 n d).mpr ⟨hn,hd,e⟩⟩

include Z in
theoremₛ resolve_rows (hw : M.IsOmega ω) (pos : order)
    (split : OmegaSplit_d M ω B) (hp : M.mem p A) (H : M.Domain) :
    ∃ q, M.mem q A ∧ M.MemberSubset q p ∧ DecideRows_d M ω A H B q := by
  by_cases miss : ∃ r, M.mem r A ∧ M.MemberSubset r p ∧
      ∃ j, M.mem j ω ∧ ∃ i, M.mem i ω ∧ ¬ ∃ Q, M.mem Q A ∧ Far_d M ω A H j i r Q
  · obtain_dep ⟨r,hr,rp,h⟩ := miss
    exact ⟨r,hr,rp,.inl h⟩
  let ρ := (((Definable.nilEnv ω).push ω).push A).push H
  let φ : BinarySchema 3 := {
    code := closedₛ slice_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel j F : φ.denote ρ j F ↔ Slice_d M ω A H j F :=
    readₛ slice_sat_l M Z.1 ((ρ.push j).push F)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨K,count,cover,only⟩ := collect Z hw
    (ZF.exists_inclusionInjection zf pairs (show M.MemberSubset ω ω from fun _ h => h)) φ ρ _ rel
    (fun j _ => slice_exists Z ω A H j)
  obtain_dep ⟨C,U,inc,_,charts,club,guard⟩ := split_base Z hw pos
  obtainₛ L,ins := ⟪K ∪ {p}⟫
  obtain_dep ⟨N,nc,ln⟩ := club.unbounded L (by
    intro F hf
    rcases (ins F).mp hf with h | eq
    · obtain_dep ⟨j,_,law⟩ := only F h
      exact charts F law.1
    exact eq.symm ▸ inc p hp) (ZF.countable_insert_l pairs zf hw count ins)
  obtain_dep ⟨X,xb,cuts⟩ := RowQuotient.split_hull Z hw split (club.members N nc).2
  obtain_dep ⟨q,hq,_,Y,compl,left,right⟩ := guard N nc X cuts p (ln p ((ins p).mpr (.inr rfl))) hp
  have qp := ((pos.2.2.2 q p).mp hq.2.2).2.2
  refine ⟨q,hq.1,qp,.inr ⟨X,xb,?_⟩⟩
  intro j hj i hi r hr rq
  obtain_dep ⟨F,fk,law⟩ := cover j hj
  have fn := ln F ((ins F).mpr (.inl fk))
  have use {s X} (hs : M.mem s A) (sq : M.MemberSubset s q) (h : Answer_d M ω A F X i s) :
      ∃ n, M.mem n ω ∧ M.mem i n ∧ M.mem n X ∧ RowMark_d M A H j n s := by
    rcases h with ⟨k,hk,no⟩ | ⟨n,hn,ine,nx,mark⟩
    · exfalso
      refine miss ⟨s,hs,go sq qp,j,hj,k,hk,?_⟩
      rintro ⟨v,hv,vs,n,hn,kn,mark⟩
      exact no n hn kn v hv vs ((slice_mark law hn).mpr mark)
    exact ⟨n,hn,ine,nx,(slice_mark law hn).mp mark⟩
  obtain_dep ⟨s,hs,sr,yes⟩ := left F fn i hi r hr rq
  obtain_dep ⟨a,ha,ia,ax,ma⟩ := use hs (go sr rq) yes
  obtain_dep ⟨t,ht,ts,no⟩ := right F fn i hi s hs (go sr rq)
  obtain_dep ⟨b,hb,ib,by',mb⟩ := use ht (go ts (go sr rq)) no
  exact ⟨t,ht,go ts sr,⟨a,ha,ia,ax,row_mark_down ts ma⟩,b,hb,ib,((compl b).mp by').2,mb⟩

variable {V : M.Domain → Prop}
local_alias "later" => extension_l M zf A T A V

/-- No enumeration of the ground model is required for this single
step, and the original family supplies a splitter for all new rows. -/
theoremₛ preserve_omega_split (hw : M.IsOmega ω) (pos : order)
    (gen : Generic_d M A T A V) (ez : (later).Models ZFC)
    (e : M.Domain → (later).Domain)
    (checks : ∀ a s, Check_d M S a s → Qval_d M A T A V s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    (split : OmegaSplit_d M ω B) : OmegaSplit_d (later) (e ω) (e B) :=
  omega_split_of_rows Z ((pos.2.1 S).mpr ⟨fun _ h => h,pos.1⟩) pos.2.2.2 split
    (fun _ hp => resolve_rows Z hw pos split hp) gen ez e checks full inj

end Laver
end InfinitaryCombinatorics.CountableSupport
