import RandomMirrors

/-! The factor answer for a possibly new list of active old trials. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomPreservation RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω
variable {π : M.Domain}

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Reply_d / reply_m (w D Q E J π A T N x X s) in M using I :=
  ⟪∃ k ∈ w,
    (∃ p ∈ D, ∃ H ∈ Q, ∃ l ∈ w, At_d(X,k,p,H,l) ∧
      ∃ v ∈ A, entry_sat_l(p,v,π) ∧ entry_sat_l(s,v,T) ∧
      ∃ K, RandomCode.decisions_sat_l(w,A,T,K) ∧ Retains_d(D,π,H,K) ∧
        RandomTree.keeps_sat_l(w,A,T,E,J,x,k,l,K,s)) ∧
    ∀ H ∈ N, H ∈ Q → ∃ K, RandomCode.decisions_sat_l(w,A,T,K) ∧ Retains_d(D,π,H,K) ∧
      ∀ r ∈ A, entry_sat_l(r,s,T) → ∃ u ∈ A, entry_sat_l(u,r,T) ∧
        ∃ j ∈ w, ∀ d ∈ A, entry_sat_l(d,u,T) → RandomCode.miss_sat_l(w,E,J,x,k,j,K,d)⟫
end

/-- The incoming list can be new. Transfer it inside the lifted
hull and pull the factor's answer back to the same entry. -/
theoremₛ respond (order : Cond_order_d M A T A) (data : Tools_d pairs w D Q E J π A T z)
    (hull : Hsub_d pairs w χ I N) (wn : M.mem w N) (zn : M.mem z N)
    (pass : Passes_d pairs w E J N x)
    (xn : M.mem X N) (seq : func X w B)
    (single : ∀ p, M.mem p D → ∀ r v, ent p r π → ent p v π → r = v)
    (active : ∀ i, M.mem i w → ∃ p H l v, M.mem p D ∧ M.mem H Q ∧ M.mem l w ∧
      At_d M X i p H l ∧ ent p v π ∧ M.mem v A ∧ ent v u T)
    (hu : M.mem u A) :
    ∃ s, M.mem s A ∧ ent s u T ∧ Mstr_d M A T A N s ∧ Reply_d pairs w D Q E J π A T N x X s := by
  obtain_dep ⟨P,V,W,U,O,C,h,f,key,bank,pr,rect,pd,box,club,fn,transfer,funF,send⟩ := data
  obtain ⟨cn,hn,ff⟩ := tag_from Z hull zn key
  have source : func X w O := by
    refine ⟨seq.1,seq.2.1,?_⟩
    intro i hi
    obtain_dep ⟨p,H,l,_,hp,hq,hl,⟨a,tag,ia⟩,_⟩ := active i hi
    exact ⟨a,triple_mem Z pd box hp hq hl tag,ia⟩
  obtain_dep ⟨Y,xy,fy,labels⟩ := send X source (mirror Z (by
    intro i hi
    obtain_dep ⟨p,H,l,v,hp,hq,hl,trial,pv,hv,_⟩ := active i hi
    obtain_dep ⟨K,hk,kp',_⟩ := transfer H hq
    obtain_dep ⟨a,tag⟩ := RandomTree.tag Z v K l
    exact ⟨a,triple_mem Z pr rect hv kp' hl tag,p,H,l,v,K,trial,pv,hk,tag⟩))
  have yn := hull_lookup Z hull funF ff xn xy
  obtain_dep ⟨k,hk,a,v,K,l,s,ka,tag,hv,hp,hl,sv,ms,keep,safe⟩ :=
    club χ I N hull wn cn x pass Y yn fy
  obtain_dep ⟨p,H,l',r,U',⟨a',tag',ka'⟩,pv,hk',tag''⟩ := labels k a ka
  obtain ⟨vr,ku,ll⟩ := tag_eq tag tag''
  subst r U' l'
  obtain_dep ⟨q,H',l',r,hq,hh,_,⟨a'',tag₀,ka''⟩,qr,_,ru⟩ := active k hk
  have eq := seq.1.2 k a' a'' ka' ka''
  subst a''
  obtain ⟨pq,hh',ll⟩ := tag_eq tag' tag₀
  subst q H' l'
  have same := single p hq v r pv qr
  subst r
  obtain_dep ⟨K',hk₀,_,ret⟩ := transfer H hh
  have ke := fn.2 H K K' hk' hk₀
  subst K'
  refine ⟨s,sv.1,order.trans s v u sv.1 hv hu sv.2.2 ru,ms,k,hk,
    ⟨p,hq,H,hh,l,hl,⟨a',tag',ka'⟩,v,hv,pv,sv.2.2,K,(bank K).mp hp,ret,keep⟩,?_⟩
  intro H hN hQ
  obtain_dep ⟨K,hk,kp',ret⟩ := transfer H hQ
  exact ⟨K,(bank K).mp kp',ret,safe K (hull_lookup Z hull fn hn hN hk) kp'⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
