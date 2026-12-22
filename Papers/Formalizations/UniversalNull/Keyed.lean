import Formalizations.UniversalNull.Ordinary

/-! Bounded permutations of keys on the ordinary product. The order
on the set of keys is the empty relation. Thus the first automorphism
is simply a permutation. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
variable {A C E H J K Y U G S z F L W : M.Domain}

section
variable (M : Structure.{u})
set_predicate Keyed_d / keyed_m (w P z C H l) in M :=
  ⟪aut_sat_l(C,H,C,l) ∧ ∃ f, aut_sat_l(w,z,w,f) ∧
    (∃ n ∈ w, ∀ i ∈ w, i ∉ n → entry_sat_l(i,i,f)) ∧
    ∀ c d, entry_sat_l(c,d,l) → ∃ p q a, kpair_sat_l(c,p,a) ∧
      kpair_sat_l(d,q,a) ∧ movesKeys_sat_l(w,P,f,p,q)⟫
end

theoremₛ keyed_id (hw : M.IsOmega w) (plain : Ordinary_d pairs D V E J C H)
    (P z : M.Domain) : ∃ l, Keyed_d M w P z C H l ∧ ∀ c d, ent c d l ↔ M.mem c C ∧ d = c := by
  obtain_dep ⟨l,aut,id⟩ := aut_id_l zf C H C
  obtain_dep ⟨f,perm,refl⟩ := aut_id_l zf w z w
  obtain_dep ⟨n,_,hn⟩ := hw.1.1
  refine ⟨l,⟨aut,f,perm,⟨n,hn,fun i hi _ => (refl i i).mpr ⟨hi,rfl⟩⟩,?_⟩,id⟩
  intro c d cd
  obtain ⟨hc,e⟩ := (id c d).mp cd
  subst d
  obtain_dep ⟨p,_,a,_,pair⟩ := (plain.1 c).mp hc
  refine ⟨p,p,a,pair,pair,?_⟩
  intro i _ j ij
  rw [((refl i j).mp ij).2]
  exact fun _ _ _ => Iff.rfl

include Z in
theoremₛ keyed_inverse (key : Keyed_d M w P z C H l) :
    ∃ m, Keyed_d M w P z C H m ∧ ∀ c d, ent c d m ↔ ent d c l := by
  obtain_dep ⟨aut,f,perm,⟨n,hn,bound⟩,move⟩ := key
  obtain_dep ⟨m,inv,read⟩ := aut_inverse_l zf aut
  obtain_dep ⟨g,ip,read'⟩ := aut_inverse_l zf perm
  refine ⟨m,⟨inv,g,ip,⟨n,hn,fun i hi h => (read' i i).mpr (bound i hi h)⟩,?_⟩,read⟩
  intro c d cd
  obtain_dep ⟨p,q,a,dp,cq,h⟩ := move d c ((read c d).mp cd)
  refine ⟨q,p,a,cq,dp,?_⟩
  intro i _ j ij x hx t
  exact (h j (ip.domain i j ij).2 i ((read' i j).mp ij) x hx t).symm

include Z in
theoremₛ keyed_comp (hw : M.IsOmega w) (firstKey : Keyed_d M w P z C H l)
    (secondKey : Keyed_d M w P z C H m) :
    ∃ t, Keyed_d M w P z C H t ∧ Composite_d M l m t := by
  obtain_dep ⟨aut,f,perm,⟨i,hi,bi⟩,move⟩ := firstKey
  obtain_dep ⟨aut',g,perm',⟨j,hj,bj⟩,move'⟩ := secondKey
  obtain_dep ⟨t,prod,read⟩ := aut_comp_l zf aut aut'
  obtain_dep ⟨h,comp,read'⟩ := aut_comp_l zf perm' perm
  obtain_dep ⟨n,hn,in',jn⟩ := join_nat Z hw hi hj
  refine ⟨t,⟨prod,h,comp,⟨n,hn,?_⟩,?_⟩,read⟩
  · intro k hk kn
    exact (read' k k).mpr ⟨k,bj k hk (fun kj => kn (jn k kj)),bi k hk (fun ki => kn (in' k ki))⟩
  intro c d cd
  obtain_dep ⟨e,ce,ed⟩ := (read c d).mp cd
  obtain_dep ⟨p,q,a,cp,eq,hf⟩ := move c e ce
  obtain_dep ⟨s,r,b,es,dr,hg⟩ := move' e d ed
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M eq es
  refine ⟨p,r,a,cp,dr,?_⟩
  intro k hk v kv x hx u
  obtain_dep ⟨y,ky,yv⟩ := (read' k v).mp kv
  exact (hg k hk y ky x hx u).trans (hf y (perm'.domain k y ky).2 v yv x hx u)

theoremₛ product_move (plain : Ordinary_d pairs D V E J C H)
    (empty : ∀ v, ¬ M.mem v z) (sw : Swap_d pairs w f)
    (trans : Transport_d pairs w P D V f g) :
    ∃ l, Keyed_d M w P z C H l ∧ ∀ c d p q a, M.mem c C → KPair_d M c p a →
      KPair_d M d q a → ent p q g → ent c d l := by
  have aut := as_automorphism Z trans
  have perm : Aut_d M w z w f := by
    have rev := sw.2.1
    refine aut_of_bij_l Z.1 (KP.exists_pair kp)
      ⟨⟨sw.1,fun i j k ik jk => sw.1.1.2 k i j (rev i k ik) (rev j k jk)⟩,?_⟩ ?_ ?_
    · intro i hi
      obtain_dep ⟨j,hj,ij⟩ := sw.1.2.2 i hi
      exact ⟨j,hj,rev i j ij⟩
    · intro i j x y _ _
      exact ⟨fun ⟨v,_,h⟩ => (empty v h).elim,fun ⟨v,_,h⟩ => (empty v h).elim⟩
    intro i j ij
    exact ⟨fun e => (proper Z (sw.1.input_mem_of_pairMember ij) e).elim,
      fun e => (proper Z (sw.1.output_mem_of_pairMember ij) e).elim⟩
  obtainₛ l,fn,read := ⟪c ∈ C ↦ d ∈ C | ∃ p q a, kpair_sat_l(c,p,a) ∧
    kpair_sat_l(d,q,a) ∧ entry_sat_l(p,q,g)⟫ using pairs
  case total =>
    intro c hc
    obtain_dep ⟨p,hp,a,_,cp⟩ := (plain.1 c).mp hc
    obtain_dep ⟨q,pq⟩ := aut.total p hp
    obtain_dep ⟨d,dq⟩ := (pairs).total q a
    exact ⟨d,p,q,a,cp,dq,pq⟩
  case unique =>
    rintro c _ d e ⟨p,q,a,cp,dq,pq⟩ ⟨s,t,b,cs,et,st⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M cp cs
    exact (pairs).unique dq ((aut.functional p t q st pq) ▸ et)
  case bound =>
    rintro c d hc ⟨p,q,a,cp,dq,pq⟩
    obtain_dep ⟨s,_,b,hb,cs⟩ := (plain.1 c).mp hc
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M cp cs
    exact (plain.1 d).mpr ⟨q,(aut.domain p q pq).2,a,hb,dq⟩
  refine ⟨l,⟨?_,f,perm,sw.2.2,?_⟩,fun c d p q a hc cp dq pq =>
    (read c d).mpr ⟨hc,p,q,a,cp,dq,pq⟩⟩
  · refine aut_of_bij_l Z.1 (KP.exists_pair kp) ⟨⟨fn,?_⟩,?_⟩ ?_ ?_
    · intro c d e ce de
      obtain_dep ⟨_,p,q,a,cp,eq,pq⟩ := (read c e).mp ce
      obtain_dep ⟨_,s,t,b,ds,et,st⟩ := (read d e).mp de
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M eq et
      exact (pairs).unique cp ((aut.injective s p q st pq) ▸ ds)
    · intro d hd
      obtain_dep ⟨q,hq,a,ha,dq⟩ := (plain.1 d).mp hd
      obtain_dep ⟨p,pq⟩ := aut.onto q hq
      obtain_dep ⟨c,cp⟩ := (pairs).total p a
      have hc := (plain.1 c).mpr ⟨p,(aut.domain p q pq).1,a,ha,cp⟩
      exact ⟨c,hc,(read c d).mpr ⟨hc,p,q,a,cp,dq,pq⟩⟩
    · intro c d e u ce du
      obtain_dep ⟨hc,p,q,a,cp,eq,pq⟩ := (read c e).mp ce
      obtain_dep ⟨hd,s,t,b,ds,ut,st⟩ := (read d u).mp du
      have he := fn.output_mem_of_pairMember ce
      have hu := fn.output_mem_of_pairMember du
      rw [plain.2 c d,plain.2 e u,coord cp ds,coord eq ut,aut.order p s q t pq st]
      exact ⟨fun h => ⟨he,hu,h.2.2⟩,fun h => ⟨hc,hd,h.2.2⟩⟩
    intro c d cd
    exact ⟨fun e => (proper Z (fn.input_mem_of_pairMember cd) e).elim,
      fun e => (proper Z (fn.output_mem_of_pairMember cd) e).elim⟩
  intro c d cd
  obtain_dep ⟨_,p,q,a,cp,dq,pq⟩ := (read c d).mp cd
  exact ⟨p,q,a,cp,dq,trans.2.1 p q pq⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
