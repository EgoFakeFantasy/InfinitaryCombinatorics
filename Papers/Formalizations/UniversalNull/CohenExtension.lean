import Formalizations.UniversalNull.CohenLetters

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
variable (alphabet : prod Y T w)
    (strings : ∀ p, M.mem p F ↔ Fn_d pairs w w Y p)
    (ord : Cond_order_d M B R z) (ed : M.MemberSubset e B) (dd : M.MemberSubset d B)
local_alias "step" => ord.trans
variable (grid : CohenGrid_d M e d R F L)

include ord ed dd grid

theoremₛ cell_below (cell : Cell_d M e d F L a p x) (hr : M.mem r e)
    (rx : ent r x R) (hb : M.mem b d) (rb : ent r b R) :
    ∃ s, M.mem s d ∧ ent s a R ∧ ent s b R := by
  obtain_dep ⟨s,q,y,cy,yr⟩ := grid.1 r hr
  have ya := ed y cy.1
  have ra := ed r hr
  have xa := ed x cell.1
  have ad := cell.2.1
  have xa' := (grid.2.1 a p x cell a ad).mpr (ord.refl a (dd a ad))
  have ya' := (step) y x a ya xa (dd a ad) ((step) y r x ya ra xa yr rx) xa'
  exact ⟨s,cy.2.1,(grid.2.1 s q y cy a ad).mp ya',
    (grid.2.1 s q y cy b hb).mp ((step) y r b ya ra (dd b hb) yr rb)⟩

theoremₛ empty_cell (cell : Cell_d M e d F L a p x) (hi : M.mem i w)
    (miss : ¬ ∃ s, M.mem s d ∧ ent s a R ∧ ∃ m, M.mem m w ∧ Says_d M d R K i m s) :
    Failure_d M w e d R K x := by
  refine ⟨i,hi,?_⟩
  rintro r hr rx n hn ⟨b,hb,rb,ans⟩
  obtain_dep ⟨s,hs,sa,sb⟩ := cell_below ord ed dd grid cell hr rx hb rb
  exact miss ⟨s,hs,sa,n,hn,b,hb,sb,ans⟩

include hw strings alphabet in
theoremₛ next_ticket (read : LetterTable_d pairs w T e d F L W)
    (cell : Cell_d M e d F L a p x)
    (hi : M.mem i w) (empty : ¬ ∃ y, ent i y p) (hn : M.mem n w) (H α : M.Domain) :
    ∃ r, M.mem r e ∧ ent r x R ∧ Ticket_d pairs w T d e R H W α i n r := by
  by_cases yes : ∃ s, M.mem s d ∧ ent s a R ∧
      ∃ b, M.mem b T ∧ Cheap_d pairs w i b ∧ Offer_d M d R H α i n b s
  · obtain_dep ⟨s,hs,sa,b,hb,cost,v,kv,t,ht,st,vt⟩ := yes
    obtain_dep ⟨r,q,u,cy,rx,ku,iq⟩ := fill_coord Z hw alphabet strings grid cell hs sa hi empty hb hn
    have rt := (grid.2.1 s q r cy t ht).mpr st
    have wr := (read i hi b hb r cy.1).mpr ⟨cost,n,hn,s,q,u,cy,ku,iq⟩
    exact ⟨r,cy.1,rx,.inl ⟨b,hb,⟨v,kv,t,ht,rt,vt⟩,r,cy.1,ord.refl r (ed r cy.1),wr⟩⟩
  refine ⟨x,cell.1,ord.refl x (ed x cell.1),.inr ?_⟩
  rintro b hb cost r hr rx ⟨v,kv,t,ht,rt,vt⟩
  obtain_dep ⟨s,hs,sa,st⟩ := cell_below ord ed dd grid cell hr rx ht rt
  exact yes ⟨s,hs,sa,b,hb,cost,v,kv,t,ht,st,vt⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
