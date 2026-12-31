import Formalizations.UniversalNull.GridMotion
import Formalizations.UniversalNull.KeyGroup

/-! The associativity map intertwines the induced grid motions.
This applies separately to each action, without commutativity
assumptions between actions belonging to different marks. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {A B E F G H I J K L S U W Y z : M.Domain}

variable {C O N Q u v o : M.Domain}
variable {α β γ δ ε ζ η θ α' β' γ' δ' ε' ζ' : M.Domain}


theoremₛ motion_first (move : PairMotion_d M D α β γ)
    (fst : ∀ x i, ent x i p ↔ M.mem x D ∧ ∃ j, KPair_d M x i j) :
    Equivariant_d M p γ α := by
  intro x y i j xy xi yj
  obtain_dep ⟨_,a,xa⟩ := (fst x i).mp xi
  obtain_dep ⟨_,b,yb⟩ := (fst y j).mp yj
  exact ((coord xa yb).mp ((move x y).mp xy).2.2).1

theoremₛ motion_second (move : PairMotion_d M D α β γ)
    (snd : ∀ x i, ent x i p ↔ M.mem x D ∧ ∃ j, KPair_d M x j i) :
    Equivariant_d M p γ β := by
  intro x y i j xy xi yj
  obtain_dep ⟨_,a,xa⟩ := (snd x i).mp xi
  obtain_dep ⟨_,b,yb⟩ := (snd y j).mp yj
  exact ((coord xa yb).mp ((move x y).mp xy).2.2).2

theoremₛ motion_composite (comp : Composite_d M p g r)
    (ep : Equivariant_d M p α β) (eg : Equivariant_d M g β δ) :
    Equivariant_d M r α δ := by
  intro x y i j xy xi yj
  obtain_dep ⟨a,xa,ai⟩ := (comp x i).mp xi
  obtain_dep ⟨b,yb,bj⟩ := (comp y j).mp yj
  exact eg a b i j (ep x y a b xy xa yb) ai bj

theoremₛ motion_rebracket (ep : Equivariant_d M p α β)
    (nest : Grid_d M H R L W p l E K) (iso : Iso_d pairs p D V E K f)
    (mid : PairMotion_d M L β γ ε) (flat : PairMotion_d M D α γ ζ)
    (outer : PairMotion_d M E α ε η) : Equivariant_d M f ζ η := by
  intro x y i j xy xi yj
  obtain_dep ⟨h,a,b,t,key,hb,ta,it⟩ := iso.2.1 x i xi
  obtain_dep ⟨k,c,d,s,pair,kd,sc,js⟩ := iso.2.1 y j yj
  obtain ⟨hk,ac⟩ := (coord key pair).mp ((flat x y).mp xy).2.2
  have ie := iso.1.1.1.output_mem_of_pairMember xi
  have je := iso.1.1.1.output_mem_of_pairMember yj
  have right {i h t} (hi : M.mem i E) (e : KPair_d M i h t) : M.mem t L := by
    obtain_dep ⟨_,_,_,ht,key',_⟩ := (nest.1 i).mp hi
    exact (kpair_injective_l M key' e).2 ▸ ht
  have ts := (mid t s).mpr ⟨right ie it,right je js,(coord ta sc).mpr ⟨ep h k b d hk hb kd,ac⟩⟩
  exact (outer i j).mpr ⟨ie,je,(coord it js).mpr ⟨hk,ts⟩⟩

theoremₛ motion_pull (pr : Projection_d pairs D V E K p)
    (a : Aut_d M D V D α) (b : Aut_d M E K E β) (ep : Equivariant_d M p α β)
    (la : Lift_d pairs D X Y α α') (lb : Lift_d pairs E N O β β')
    (reg : Regular_d M D V X Y z)
    (emb : Embedding_d pairs D p N O z X Y F U) : Equivariant_d M F β' α' := by
  intro x y i j xy xi yj
  have im := emb.1.function
  apply write_motion Z a la reg (im.output_mem_of_pairMember xi) (im.output_mem_of_pairMember yj)
  intro c d cd
  obtain ⟨hc,hd⟩ := a.domain c d cd
  obtain_dep ⟨u,_,cu⟩ := pr.1.2.2 c hc
  obtain_dep ⟨v,_,dv⟩ := pr.1.2.2 d hd
  exact (read_pull Z pr ((emb.2.1 y j).mp yj).2 cu).trans
    ((read_motion Z b lb xy (ep c d u v cd cu dv)).trans
      (read_pull Z pr ((emb.2.1 x i).mp xi).2 dv).symm)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
