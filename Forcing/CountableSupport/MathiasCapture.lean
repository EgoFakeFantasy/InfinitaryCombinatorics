import MathiasBlocks
import PureCover
import PureWindows

/-! The Laver property for Mathias forcing with all infinite reservoirs. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Mathias
variable {ω top w z₀ o e N θ U Q O I z d l h g c κ A L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f t P W γ δ α : M.Domain}

/-- After j reservations, there are at most 2^j possible sub-stems.
Work with the actual power set as the index, without choosing a
standard enumeration of its members. -/
theoremₛ costs (hw : M.IsOmega ω) :
    ∃ G, Narrow.Costs pairs ω G ∧ ∀ j Y, Entry_d M j Y G → M.IsPowerSetOf Y j := by
  obtainₛ X,_rng,G,fn,law := ⟪j ∈ ω ↦ Y | Formula.satisfies_isPowerSet_iff(Y,j)⟫ using pairs
  case total => exact fun j _ => ZF.exists_powerSet zf j
  case unique =>
    intro j _ P Q py pq
    exact Z.1.eq_of_same_members P Q (fun x => (py x).trans (pq x).symm)
  refine ⟨G,⟨?_,fn.1.2,?_,?_⟩,fun j Y e => ((law j Y).mp e).2⟩
  · intro j hj
    obtain_dep ⟨Y,_,jy⟩ := fn.2.2 j hj
    exact ⟨Y,jy⟩
  · intro j Y jy
    obtain ⟨hj,py⟩ := (law j Y).mp jy
    exact ZF.finite_power_l zf pairs hw
      ⟨j,hj,ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩ py
  intro j Y empty jy x y hx hy
  have py := ((law j Y).mp jy).2
  exact Z.1.eq_of_same_members x y (fun u => iff_of_false
    (fun h => empty u ((py x).mp hx u h)) (fun h => empty u ((py y).mp hy u h)))

/-- The common tail yields a predense list below the fusion. -/
theoremₛ list_stage (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T top)
    (pool : StemPool_d pairs ω s a) (hi : M.mem i ω)
    (part : Parts_d pairs ω s a R i d b)
    (cover : ∀ x, M.mem x c → M.mem x d ∨ M.mem x b)
    (qs : KPair_d M q s c) (power : M.IsPowerSetOf X d) :
    ∃ J, M.IsSetFunctionFromTo pairs J X A ∧
      (∀ u p, Entry_d M u p J → Entry_d M i p R) ∧
      ∀ r, M.mem r A → Entry_d M r q T → ∃ u p, Entry_d M u p J ∧
        ∃ y, M.mem y A ∧ Entry_d M y r T ∧ Entry_d M y p T := by
  obtainₛ J,fn,law := ⟪u ∈ X ↦ p ∈ A | ∃ v, join_sat_l(s,u,v) ∧ kpair_sat_l(p,v,b)⟫ using pairs
  case total =>
    intro u _
    obtainₛ v,un := ⟪s ∪ u⟫
    obtain_dep ⟨p,pv⟩ := (pairs).total v b
    exact ⟨p,v,un,pv⟩
  case unique =>
    rintro u _ p r ⟨v,un,pv⟩ ⟨w,join,rw⟩
    have eq := Z.1.eq_of_same_members v w (fun x => (un x).trans (join x).symm)
    subst w
    exact kpair_unique_l M Z.1 pv rw
  case bound =>
    rintro u p hu ⟨v,un,pv⟩
    exact (pos.1 p).mpr ⟨v,b,pv,front_stem Z hw pool hi part ((power u).mp hu) un⟩
  refine ⟨J,fn,?_,?_⟩
  · intro u p up
    obtain_dep ⟨hu,v,un,pv⟩ := (law u p).mp up
    obtain_dep ⟨r,rv,ir⟩ := part.2.2.2.2.2.2 u v ((power u).mp hu) un
    exact kpair_unique_l M Z.1 rv pv ▸ ir
  intro r hr rq
  obtain_dep ⟨t,e,rt,_⟩ := (pos.1 r).mp hr
  obtain_dep ⟨u,v,p,y,z,ud,join,pv,_,hy,yr,yp,_⟩ :=
    align Z hw pos pool hi part cover qs hr rt rq
  exact ⟨u,p,(law u p).mpr ⟨(power u).mpr ud,v,join,pv⟩,y,hy,yr,yp⟩

theoremₛ table_capture (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T top)
    (test : Narrow.Test_d pairs ω a W) : Narrow.Captures M ω a W A T := by
  intro H tab valid p hp
  obtain_dep ⟨h,width,space⟩ := test.2
  obtain_dep ⟨G,cost,power⟩ := costs Z hw
  obtain_dep ⟨F,fn,windows⟩ := Narrow.windows Z hw width cost
  obtain_dep ⟨R,rule,answers⟩ := block_rule Z hw pos tab valid test.1 fn
  obtain_dep ⟨s,y,ps,pool⟩ := (pos.1 p).mp hp
  obtain_dep ⟨c,cy,big,stages⟩ := fusion Z hw rule pool (fun _ _ _ _ _ _ => trivial)
  obtain_dep ⟨q,qs⟩ := (pairs).total s c
  obtain ⟨hq,qp⟩ := tail_le Z pos hp ps qs cy big
  refine ⟨q,hq,qp,Narrow.assemble Z hw test.1 width space ?_⟩
  intro i k m ik im
  obtain_dep ⟨j,l,Y,hj,jl,il,jy,cap⟩ := windows i k ik
  obtain_dep ⟨d,b,part,cover⟩ := stages j hj
  obtainₛ X,py := ⟪𝒫(d)⟫
  obtain_dep ⟨J,ff,read,dense⟩ := list_stage Z hw pos pool hj part cover qs py
  obtain_dep ⟨_,inj⟩ := part.2.2.2.1
  obtain_dep ⟨_,incl⟩ := ZF.power_injection_l pairs zf py (power j Y jy) inj
  obtain_dep ⟨_,yk⟩ := cap
  exact Narrow.cover_word Z tab valid test.1 im il ff (ZF.exists_compositionInjection zf pairs incl yk)
    (fun u p up => answers j p (read u p up) l jl) dense

end Mathias

end InfinitaryCombinatorics.CountableSupport
