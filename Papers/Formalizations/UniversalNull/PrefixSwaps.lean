import Formalizations.UniversalNull.CylinderTransport
import Formalizations.UniversalNull.PrefixGroup

/-! Whole-key interchanges are in the very same group as the prefix moves.
This lets the empty input use the fixed-algebra calculation on the forest. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support

theoremₛ whole_keys (hw : M.IsOmega w) (power : pow P w)
    (space : prod X w P) (sw : Swap_d pairs w f) :
    ∃ N σ, M.mem N w ∧ Pieces_d pairs w P X N σ ∧
      ∀ k x l y, Point_d M σ k x l y → ent k l f ∧ x = y := by
  obtainₛ σ,graph,read := ⟪r ∈ X ↦ s ∈ X |
    s ∈ X ∧ ∃ k l x, kpair_sat_l(r,k,x) ∧ kpair_sat_l(s,l,x) ∧ entry_sat_l(k,l,f)⟫ using pairs
  case total =>
    intro r hr
    obtain_dep ⟨k,hk,x,hx,rx⟩ := (space r).mp hr
    obtain_dep ⟨l,hl,kl⟩ := sw.1.2.2 k hk
    obtain_dep ⟨s,sx⟩ := (pairs).total l x
    exact ⟨s,(space s).mpr ⟨l,hl,x,hx,sx⟩,k,l,x,rx,sx,kl⟩
  case unique =>
    rintro r _ s t ⟨_,k,l,x,rx,sx,kl⟩ ⟨_,k',m,y,ry,ty,km⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M rx ry
    obtain rfl := sw.1.1.2 k l m kl km
    exact (pairs).unique sx ty
  have sym r s (rs : ent r s σ) : ent s r σ := by
    obtain_dep ⟨hr,hs,k,l,x,rx,sx,kl⟩ := (read r s).mp rs
    exact (read s r).mpr ⟨hs,hr,l,k,x,sx,rx,sw.2.1 k l kl⟩
  have bij : M.IsSetBijectionFromTo pairs σ X X := by
    refine ⟨⟨graph,fun r s t rt st => graph.1.2 t r s (sym r t rt) (sym s t st)⟩,?_⟩
    intro r hr
    obtain_dep ⟨s,hs,rs⟩ := graph.2.2 r hr
    exact ⟨s,hs,sym r s rs⟩
  have key k x l y (xy : Point_d M σ k x l y) : ent k l f ∧ x = y := by
    obtain_dep ⟨r,s,rx,sy,rs⟩ := xy
    obtain_dep ⟨_,_,i,j,a,ra,sa,ij⟩ := (read r s).mp rs
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M rx ra
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M sy sa
    exact ⟨ij,rfl⟩
  obtain_dep ⟨m,hm,fix⟩ := sw.2.2
  obtain_dep ⟨N,hN,mN,_⟩ := above_two Z hw hm hm
  have stays i j (ij : ent i j f) (hi : ¬ M.mem i N) : i = j :=
    sw.1.1.2 i i j (fix i (sw.1.input_mem_of_pairMember ij)
      (fun im => hi (((hw.isOrdinal kp).mem hN).transitive.memberSubset mN i im))) ij
  refine ⟨N,σ,hN,⟨bij,?_⟩,key⟩
  intro k x l y xy
  obtain ⟨kl,rfl⟩ := key k x l y xy
  obtain_dep ⟨t,ht,tx⟩ := strip Z hw power (show Agree_d M m x x from fun _ _ => Iff.rfl)
  refine ⟨fun h => ⟨h.elim (stays k l kl) (fun hl => (stays l k (sw.2.1 k l kl) hl).symm),rfl⟩,
    fun _ => ⟨m,mN,m,mN,⟨t,ht,tx,tx⟩,?_⟩⟩
  rintro u hu v hv ⟨s,_,su,sv⟩
  obtain rfl := unique Z hw power hm hu hv su sv
  obtain_dep ⟨r,ru⟩ := (pairs).total k u
  obtain_dep ⟨q,qu⟩ := (pairs).total l u
  exact ⟨r,q,ru,qu,(read r q).mpr ⟨(space r).mpr ⟨k,sw.1.input_mem_of_pairMember kl,u,hu,ru⟩,
    (space q).mpr ⟨l,sw.1.output_mem_of_pairMember kl,u,hu,qu⟩,k,l,u,ru,qu,kl⟩⟩

theoremₛ swap_in_group (hw : M.IsOmega w) (power : pow P w)
    (sys : System_d pairs w P X T R b D V) (fam : Family_d pairs w P X F)
    (act : Acts_d pairs w P D V A S F G r) (motion : Motion_d pairs w P D V A S g h) :
    M.mem h G := by
  obtain_dep ⟨⟨f,sw,move⟩,lift⟩ := motion
  obtain_dep ⟨N,σ,hN,pieces,key⟩ := whole_keys Z hw power sys.1 sw
  refine (act.2.1 h).mpr ⟨σ,(act.2.2 σ h).mpr ⟨(fam σ).mpr ⟨N,hN,pieces⟩,g,
    as_automorphism Z move,?_,lift⟩⟩
  have forward p q (pq : ent p q g) : Reindexed_d M w P σ p q := by
    intro k hk x hx l _ y _ xy
    obtain ⟨kl,rfl⟩ := key k x l y xy
    exact move.2.1 p q pq k hk l kl x hx
  intro p q
  refine ⟨fun pq => ⟨move.1.1.1.input_mem_of_pairMember pq,
    move.1.1.1.output_mem_of_pairMember pq,forward p q pq⟩,?_⟩
  rintro ⟨hp,hq,pq⟩
  obtain_dep ⟨s,hs,ps⟩ := move.1.1.1.2.2 p hp
  exact reindex_unique Z sys pieces hs hq (forward p s ps) pq ▸ ps

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
