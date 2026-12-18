import LaverRequests
import LaverProper

/-! A simultaneous Laver master condition and splitting test. -/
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

section
variable (M : Structure.{u})

set_predicate Answer_d / answer_m (ω A H X i s) in M :=
  ⟪(∃ k ∈ ω, ends_sat_l(ω,A,H,k,s)) ∨ ∃ n ∈ ω, i ∈ n ∧ n ∈ X ∧ marks_sat_l(A,H,n,s)⟫

set_predicate Protect_d / protect_m (ω A K X q) in M :=
  ⟪∀ H ∈ K, ∀ i ∈ ω, ∀ r ∈ A, r ⊆ q → ∃ s ∈ A, s ⊆ r ∧ answer_sat_l(ω,A,H,X,i,s)⟫

set_predicate Guard_d / guard_m (ω A K X q) in M :=
  ⟪∃ Y, (∀ n, n ∈ Y ↔ n ∈ ω ∧ ¬ n ∈ X) ∧ protect_sat_l(ω,A,K,X,q) ∧
    protect_sat_l(ω,A,K,Y,q)⟫
end

def Visits (A G q : M.Domain) : Prop :=
  ∀ D, M.mem D G → ∀ r, M.mem r A → M.MemberSubset r q →
    ∃ d, M.mem d A ∧ M.mem d D ∧ ∃ s, M.mem s A ∧ M.MemberSubset s r ∧ M.MemberSubset s d

theoremₛ visits_protect (visited : Visits (M := M) A G q)
    (requests : ∀ H, M.mem H K → ∀ i, M.mem i ω →
        ∃ D, M.mem D G ∧ ∀ d, M.mem d D ↔ M.mem d N ∧ Colour_d M ω A H X i d) :
    Protect_d M ω A K X q := by
  intro H hk i hi r hr rq
  obtain_dep ⟨D,hd,law⟩ := requests H hk i hi
  obtain_dep ⟨d,_,mem,s,hs,sr,sd⟩ := visited D hd r hr rq
  rcases ((law d).mp mem).2 with ⟨k,hk',no⟩ | ⟨n,hn,ine,nx,hit⟩
  · exact ⟨s,hs,sr,.inl ⟨k,hk',fun n hn kn y hy ys => no n hn kn y hy (go ys sd)⟩⟩
  obtain_dep ⟨y,hy,ys,yes⟩ := hit s hs sd
  exact ⟨y,hy,go ys sr,.inr ⟨n,hn,ine,nx,yes⟩⟩

/-- The same condition is a genuine master and handles both colours
for every column. K may be a strict subcollection of the hull. -/
theoremₛ guard_master (hw : M.IsOmega ω) (pos : order)
    (small : M.CardinalLessOrEqual pairs N ω) (ready : Ready pairs ω S A T N)
    (count : M.CardinalLessOrEqual pairs K ω)
    (closed : ∀ H, M.mem H K → Reflects pairs ω S A H N)
    (cuts : ∀ Y, M.mem Y N → InfiniteReal_d M ω Y → Split_d M ω Y X)
    (hp : M.mem p A) (pn : M.mem p N) :
    ∃ q, Below_d M A T A q p ∧ Mstr_d M A T A N q ∧ Guard_d M ω A K X q := by
  obtain_dep ⟨B,R,m⟩ := auxiliary Z hw pos
  obtainₛ Y,law := ⟪n ∈ ω | ¬ n ∈ X⟫
  obtain_dep ⟨U,su,du,ru⟩ := dense_requests Z hw pos m small ready
  obtain_dep ⟨E,se,de,re⟩ := colour_requests Z hw pos m count closed (X := X)
    (fun W wn big i hi => (cuts W wn big i hi).1)
  obtain_dep ⟨L,sl,dl,rl⟩ := colour_requests Z hw pos m count closed (X := Y) (by
    intro W wn big i hi
    obtain_dep ⟨n,nw,ine,nx⟩ := (cuts W wn big i hi).2
    exact ⟨n,nw,ine,(law n).mpr ⟨big.1 n nw,nx⟩⟩)
  obtain_dep ⟨P,un⟩ := KP.exists_unionOfTwo kp U E
  obtain_dep ⟨G,all⟩ := KP.exists_unionOfTwo kp P L
  have size := ZF.countable_union_two_l pairs zf hw
    (ZF.countable_union_two_l pairs zf hw su se un) sl all
  have tasks D (hd : M.mem D G) : Solves pairs ω S A N D := by
    rcases (all D).mp hd with left | right
    · exact ((un D).mp left).elim (du D) (de D)
    exact dl D right
  have u : M.MemberSubset U G := fun x hx => (all x).mpr (.inl ((un x).mpr (.inl hx)))
  obtain_dep ⟨D,hd,_⟩ := ru p pn
  obtain_dep ⟨q,hq,qp,visited⟩ := paved_fusion Z hw pos m hp pn (u D hd) tasks size
  have nz : q ≠ A := fun eq => KP.mem_irrefl_d kp A (eq ▸ hq)
  refine ⟨q,⟨hq,nz,(pos.2.2.2 q p).mpr ⟨hq,hp,qp⟩⟩,⟨hq,nz,?_⟩,Y,law,
    visits_protect (fun x hx => visited x ((all x).mpr (.inl ((un x).mpr (.inr hx))))) re,
    visits_protect (fun x hx => visited x ((all x).mpr (.inr hx))) rl⟩
  intro H hn dense r hr
  obtain_dep ⟨F,hf,req⟩ := ru H hn
  obtain_dep ⟨d,_,df,s,hs,sr,sd⟩ := visited F (u F hf) r hr.1 ((pos.2.2.2 r q).mp hr.2.2).2.2
  obtain ⟨dn,bar⟩ := (req d).mp df
  obtain_dep ⟨t,ts⟩ := (tall Z hw m (forget Z hw pos m hs)).1
  obtain_dep ⟨a,ah,an,y,le,ya⟩ := compatible_label Z hw pos m ready hs ts dn hn (bar dense)
    (fun x hx _ => sd x hx)
  exact ⟨a,ah,an,y,⟨le.1,le.2.1,(pos.2.2.2 y r).mpr
    ⟨le.1,hr.1,go ((pos.2.2.2 y s).mp le.2.2).2.2 sr⟩⟩,ya⟩

end Laver
end InfinitaryCombinatorics.CountableSupport
