import Formalizations.UniversalNull.StateChain
import Formalizations.UniversalNull.SquareChain

/-! Compose the actual choices of names at consecutive steps. At a limit transport their agreement to the common lower forcing. -/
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

include chain in
theoremₛ pass_next (hj : M.mem j θ) (ij : M.mem i j) (succ : M.SuccessorOf j i)
    (rt : LevelRate_d M w E i t) :
    ∃ u, LevelRate_d M w E j u ∧ RatePass_d M E A i j t u := by
  obtain_dep ⟨D,V,b,C,S,f,d,nt⟩ := rt
  obtain_dep ⟨U,T,c,X,R,h,x,_⟩ := vertex _ hj
  obtain_dep ⟨L,I,map⟩ := links _ hj _ ij
  obtain_dep ⟨v,u,tv,nu,ok⟩ := level_square Z chain hj ij d x map succ t nt
  exact ⟨u,⟨U,T,c,X,R,h,x,nu⟩,U,T,c,X,R,h,L,I,v,x,map,tv,ok⟩

include hw chain enum onto in
theoremₛ pass_chain (hk : M.mem k θ) (jk : M.mem j k) (ij : M.mem i j)
    (rt : LevelRate_d M w E i t) (ru : LevelRate_d M w E j u) (rr : LevelRate_d M w E k r)
    (one : RatePass_d M E A i j t u) (two : RatePass_d M E A j k u r) :
    RatePass_d M E A i k t r := by
  have hj := chain.1.transitive _ hk _ jk
  have ik := (chain.1.mem hk).transitive _ jk _ ij
  obtain_dep ⟨D,V,b,C,S,f,d,nt⟩ := rt
  obtain_dep ⟨U,T,c,X,R,h,x,nu⟩ := ru
  obtain_dep ⟨B,J,a,Y,W,l,y,z,ha,hi,_⟩ := vertex _ hk
  have nr := read_level rows y rr
  obtain_dep ⟨L,I,li⟩ := links _ hj _ ij
  obtain_dep ⟨F,G,fg⟩ := links _ hk _ jk
  obtain_dep ⟨H,K,hh⟩ := links _ hk _ ik
  obtain_dep ⟨od,_,_,hb,top,⟨_,right,sec⟩,_⟩ := level_face Z chain hj ij d x li
  obtain_dep ⟨ou,_,_,hc,high,⟨_,next,up⟩,_⟩ := level_face Z chain hk jk x y fg
  obtain_dep ⟨v,tv,vu⟩ := read_pass Z rows edges x li one
  obtain_dep ⟨s,us,sr⟩ := read_pass Z rows edges y fg two
  obtain ⟨bottom,above⟩ := level_composite Z chain hk jk ij li fg hh
  obtain_dep ⟨q,tq,qr⟩ := compose_assignments Z hw od hb top ou right sec hc high enum onto
    z next up ha hi nt tv nu vu us nr sr bottom above
  exact ⟨B,J,a,Y,W,l,H,K,q,y,hh,tq,qr⟩

include chain enum onto in
theoremₛ pass_above (hk : M.mem k θ) (jk : M.mem j k) (ij : M.mem i j)
    (level : PriceLevel_d M E k B J a Y W l) (base : PricedVertex_d pairs B J a Y W l)
    (left : PriceLink_d M A i k H K) (right : PriceLink_d M A j k F G)
    (tv : Nmap_d M H t v) (us : Nmap_d M F u s) (pass : RatePass_d M E A i j t u) :
    ∃ I, Composite_d M I G K ∧ NamedAgreement_d M B J a v I s := by
  have hj := chain.1.transitive _ hk _ jk
  obtain_dep ⟨U,T,c,X,R,h,x,_⟩ := vertex _ hj
  obtain_dep ⟨L,I,li⟩ := links _ hj _ ij
  obtain_dep ⟨ou,_,_,hc,high,⟨_,next,up⟩,_⟩ := level_face Z chain hk jk x level right
  obtain_dep ⟨r,tr,ru⟩ := read_pass Z rows edges x li pass
  obtain ⟨bottom,above⟩ := level_composite Z chain hk jk ij li right left
  obtain_dep ⟨b,rb⟩ := nmap_exists_l M zf F r
  obtain rfl := nmap_unique_l M Z.1 (check_ind_l M zf) _ _ _ _ tv (nmap_comp_l zf bottom tr rb)
  obtain_dep ⟨ob,ha,top,_⟩ := base
  have nb := nmap_name_l M zf (fun _ _ p => up.1.output_mem_of_pairMember p) rb
  have ns := nmap_name_l M zf (fun _ _ p => up.1.output_mem_of_pairMember p) us
  exact ⟨I,above,force_agreement Z ob ha top enum onto nb ns
    (mapped_agreement Z ou ob next hc high up ha top ru rb us)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
