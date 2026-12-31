import Formalizations.UniversalNull.RateHistory
import Formalizations.UniversalNull.StateLimit

/-! Construct the directed system of mapped names from a genuine initial segment of the recursive sequence. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion Samples
variable {θ θ₀ θ₁ u₂ v₀ v₁ v₂ f₀ f₁ F₀ F₁ D₀ D₁ O₀ O₁ R₀ R₁ S₀ S₁ : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (chain : StateChain_d pairs w θ E A)
local_alias "vertex" => chain.2.2.2.1
local_alias "links" => chain.2.2.2.2.1
local_alias "rows" => chain.2.1
local_alias "edges" => chain.2.2.1
variable (hk : M.mem k θ) (rk : M.mem r k)
    (lim : ∀ j, M.mem j k → ∃ i, M.mem i k ∧ M.mem j i)
    (seq : M.IsSequenceOfLength pairs s k)
    (hist : RateHistory_d M w E A r u s k)
    (level : PriceLevel_d M E k U T c X R h)
    (base : PricedVertex_d pairs U T c X R h)
    (image : HistoryImage_d M A r s k F)

include Z lim in
theoremₛ common_later (ord : M.IsOrdinal k) (ik : M.mem i k) (jk : M.mem j k) :
    ∃ l, M.mem l k ∧ M.mem i l ∧ M.mem j l := by
  rcases ord.compare_eq_l Z.1 ik jk with rfl | ij | ji
  · obtain_dep ⟨l,lk,jl⟩ := lim _ ik
    exact ⟨l,lk,jl,jl⟩
  · obtain_dep ⟨l,lk,jl⟩ := lim _ jk
    exact ⟨l,lk,(ord.mem lk).transitive _ jl _ ij,jl⟩
  obtain_dep ⟨l,lk,il⟩ := lim _ ik
  exact ⟨l,lk,il,(ord.mem lk).transitive _ il _ ji⟩

include chain hk seq image in
theoremₛ history_row (ik : M.mem i k) (ri : Active_d M r i) :
    ∃ L I t v, PriceLink_d M A i k L I ∧ ent i t s ∧ Nmap_d M L t v ∧ ent I v F := by
  obtain_dep ⟨L,I,li⟩ := links _ hk _ ik
  obtain_dep ⟨t,it⟩ := (seq.2.2 _).mp ik
  obtain_dep ⟨v,tv⟩ := nmap_exists_l M zf L t
  exact ⟨L,I,t,v,li,it,tv,(image _ _).mpr ⟨i,ik,ri,L,t,li,it,tv⟩⟩

include enum onto chain hk rk lim seq hist level base image in
theoremₛ history_system : StateSystem_d pairs w U T c X R h F := by
  refine ⟨?_,?_,?_,?_⟩
  · obtain_dep ⟨_,I,_,v,_,_,_,iv⟩ := history_row Z chain hk seq image rk (.inl rfl)
    exact ⟨I,v,iv⟩
  · intro I v iv
    obtain_dep ⟨i,ik,ri,L,t,li,it,tv⟩ := (image _ _).mp iv
    obtain_dep ⟨D,V,b,C,S,f,d,nt⟩ := ((hist _ ik _ it).2 ri).1
    exact ⟨D,V,b,C,S,f,L,t,level_face Z chain hk ik d level li,nt,tv⟩
  · intro I v J t iv jt
    obtain_dep ⟨i,ik,ri,L,a,li,ia,av⟩ := (image _ _).mp iv
    obtain_dep ⟨j,jk,rj,B,b,bj,jb,bt⟩ := (image _ _).mp jt
    have ok := chain.1.mem hk
    obtain_dep ⟨l,lk,il,jl⟩ := common_later Z lim ok ik jk
    have rl : Active_d M r l := .inr (ri.elim (fun e => e.symm ▸ il)
      (fun h => (ok.mem lk).transitive _ il _ h))
    obtain_dep ⟨N,K,d,y,nk,ld,dy,ky⟩ := history_row Z chain hk seq image lk rl
    have ext := ((hist _ lk _ ld).2 rl).2
    obtain_dep ⟨P,pk,pay⟩ := pass_above Z enum onto chain hk lk il level base li nk av dy
      (ext _ il ri _ ia)
    obtain_dep ⟨Q,qk,pay'⟩ := pass_above Z enum onto chain hk lk jl level base bj nk bt dy
      (ext _ jl rj _ jb)
    exact ⟨K,y,P,Q,ky,pk,qk,pay,pay'⟩
  intro y hy
  obtain_dep ⟨x,hx,i,ik,ri,L,I,p,li,px,xy⟩ := later_image Z chain hk rk lim level hy
  obtain_dep ⟨t,it⟩ := (seq.2.2 _).mp ik
  obtain_dep ⟨v,tv⟩ := nmap_exists_l M zf L t
  exact ⟨x,hx,I,v,p,(image _ _).mpr ⟨i,ik,ri,L,t,li,it,tv⟩,px,xy⟩

include hw enum onto chain hk rk lim seq hist in
theoremₛ rate_at_limit : ∃ v, LevelRate_d M w E k v ∧ ExtendsRates_d M E A r s k v := by
  obtain_dep ⟨U,T,c,X,R,h,lv,pv⟩ := vertex _ hk
  obtain_dep ⟨F,img⟩ := history_image Z chain hk seq r
  have sys := history_system Z enum onto chain hk rk lim seq hist lv pv img
  obtain_dep ⟨ou,hc,top,ph,ox⟩ := pv
  obtain_dep ⟨v,nv,agree⟩ := state_limit Z hw ou hc top ph ox enum onto sys
  refine ⟨v,⟨U,T,c,X,R,h,lv,nv⟩,?_⟩
  intro i ik ri t it
  obtain_dep ⟨L,I,map⟩ := links _ hk _ ik
  obtain_dep ⟨a,ta⟩ := nmap_exists_l M zf L t
  have ia := (img _ _).mpr ⟨i,ik,ri,L,t,map,it,ta⟩
  exact ⟨U,T,c,X,R,h,L,I,a,lv,map,ta,agree _ _ ia⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
