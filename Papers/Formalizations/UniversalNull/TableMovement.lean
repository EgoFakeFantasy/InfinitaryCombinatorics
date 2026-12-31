import Formalizations.UniversalNull.TableKeys
import Formalizations.UniversalNull.UnaryAdmissible
import Formalizations.UniversalNull.RowTransport

/-! The same prefix permutation carries a whole finite row onto the prescribed row in both directions. -/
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
open Forest Insertion RandomInput Prefix Support
variable {Ω : M.Domain}
variable (small : fin Ω) (cart : prod X w P) (fam : Family_d pairs w P X F)
    (left : CellRow_d pairs w P Ω Q) (right : CellRow_d pairs w P Ω O)

include hw py small cart fam left right in
theoremₛ table_movement :
    ∃ σ, M.mem σ F ∧ ∀ c A B, ent c A Q → ent c B O → CellPass_d pairs w P σ A B := by
  obtain_dep ⟨n,f,hn,sf⟩ := cell_tiles Z hw small left
  obtain_dep ⟨m,g,hm,dg⟩ := cell_tiles Z hw small right
  obtain_dep ⟨N,hN,nn,mn⟩ := join_nat Z hw hn hm
  have src := grow_row Z sf nn
  have dst := grow_row Z dg mn
  obtain_dep ⟨σ,hs,move,_⟩ := row_transport Z hw py left right hN src dst cart fam
  obtain_dep ⟨l,_,fp⟩ := (fam _).mp hs
  obtain_dep ⟨_,_,ff⟩ := left.1
  obtain_dep ⟨_,_,gg⟩ := right.1
  obtain_dep ⟨_,fu⟩ := src.1
  obtain_dep ⟨_,gv⟩ := dst.1
  refine ⟨σ,hs,?_⟩
  intro c A B ca cb
  have hc := ff.input_mem_of_pairMember ca
  obtain_dep ⟨u,_,cu⟩ := fu.2.2 c hc
  obtain_dep ⟨v,_,cv⟩ := gv.2.2 c hc
  obtain_dep ⟨A',ca',k,hk,n,hn,a,_,tu,ta⟩ := src.2 c u cu
  obtain_dep ⟨B',cb',k',hk',m,hm,b,_,tv,tb⟩ := dst.2 c v cv
  obtain rfl := ff.1.2 _ _ _ ca' ca
  obtain rfl := gg.1.2 _ _ _ cb' cb
  have sub := (hw.isOrdinal kp).transitive N hN
  exact ⟨k,sub _ hk,k',sub _ hk',n,sub _ hn,m,sub _ hm,a,b,ta,tb,
    move c u v k n a k' m b cu cv tu tv⟩

include hw py small cart fam left right in
theoremₛ table_permutation :
    ∃ σ h l, M.mem σ F ∧ UnaryAction_d pairs w P σ h ∧ Admissible_d pairs w P h l ∧
      ∀ x y, ent x y h → ((∃ c A, ent c A Q ∧ M.mem x A) ↔ ∃ c B, ent c B O ∧ M.mem y B) := by
  obtain_dep ⟨σ,hs,move⟩ := table_movement Z hw py small cart fam left right
  obtain_dep ⟨N,hN,fp⟩ := (fam σ).mp hs
  obtain_dep ⟨τ,h,l,back,rev,act,inv,adm⟩ := unary_pair Z hw py cart hN fp
  obtain_dep ⟨_,_,ff⟩ := left.1
  obtain_dep ⟨_,_,gg⟩ := right.1
  refine ⟨σ,h,l,hs,act,adm,?_⟩
  intro x y xy
  constructor
  · rintro ⟨c,A,ca,xa⟩
    obtain_dep ⟨B,_,cb⟩ := gg.2.2 _ (ff.input_mem_of_pairMember ca)
    exact ⟨c,B,cb,(pass_action Z hw py fp act (move _ _ _ ca cb)).1 _ _ xa xy⟩
  rintro ⟨c,B,cb,yb⟩
  obtain_dep ⟨A,_,ca⟩ := ff.2.2 _ (gg.input_mem_of_pairMember cb)
  have pass := reverse_pass Z rev (move _ _ _ ca cb)
  exact ⟨c,A,ca,(pass_action Z hw py back inv pass).1 _ _ yb ((adm.1.2.2.1 _ _).mp xy)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
