import Formalizations.UniversalNull.CompleteLeg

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
variable {Δ Γ Λ Φ Ψ Ξ Θ z₀ z₁ : M.Domain}
variable (stage : OpenPart_d pairs C S A R z U T F)
variable (lower : OpenPart_d pairs D V B W o Y N G)
    (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)

variable (emb : Embedding_d pairs C f B W z A R L K)
    (point : BooleanZF.Badj_d pairs B W A R L x y)

include stage lower pr emb point in
theoremₛ maps_principal (px : ent p x F) (pq : ent p q f) (qu : ent q u G) : y = u := by
  have hu := ((lower.2.2.1.1 _).mp (lower.2.2.2.1.output_mem_of_pairMember qu)).1
  have test a (ha : M.mem a B) : ent y a W ↔ ent u a W := by
    obtain_dep ⟨t,ht,at'⟩ := emb.1.function.2.2 _ ha
    exact (point.2.2 _ _ at').symm.trans ((open_part_le Z stage px ht).trans
      ((read_pull Z pr ((emb.2.1 _ _).mp at').2 pq).trans (open_part_le Z lower qu ha).symm))
  exact lower.2.1.order.antisymm _ _ point.2.1 hu ((test u hu).mpr (lower.2.1.order.refl _ hu))
    ((test y point.2.1).mp (lower.2.1.order.refl _ point.2.1))

variable (M : Structure.{u}) in
set_predicate OnPrincipals_d / onPrincipals_m (F G f g) in M :=
  ⟪∀ p q x y, entry_sat_l(p,q,f) → entry_sat_l(p,x,F) → entry_sat_l(q,y,G) → entry_sat_l(x,y,g)⟫

include stage lower od oc pr in
theoremₛ complete_projection :
    ∃ g I L K, Projection_d pairs U T Y N g ∧ Section_d pairs U T Y N g I ∧
      Embedding_d pairs C f B W z A R L K ∧
      (∀ y x, ent y x I ↔ M.mem y Y ∧ ent y x L) ∧
      OnPrincipals_d M F G f g ∧
      ∀ J, Section_d pairs C S D V f J → OnPrincipals_d M G F J I := by
  obtain rfl := Z.1.eq_of_same_members z o fun a =>
    ⟨fun h => (stage.1.2.1 _ h).elim,fun h => (lower.1.2.1 _ h).elim⟩
  obtain_dep ⟨L,K,em⟩ := cylinder_in_model Z C S D V f B W z A R oc od pr lower.1 stage.1 lower.2.1 stage.2.1
  obtain_dep ⟨g,I,pg,adj,sc,rule⟩ := positive_section Z lower.2.1 lower.2.2.1.1 stage.2.1 em.1 em.2.2.1 stage.2.2.1.1
  refine ⟨g,I,L,K,part_projection Z lower.2.2.1 stage.2.2.1 pg,part_section Z lower.2.2.1 stage.2.2.1 pg sc,
    em,rule,?_,?_⟩
  · intro p q x y pq px qy
    obtain_dep ⟨u,_,xu⟩ := pg.1.2.2 _ (stage.2.2.2.1.output_mem_of_pairMember px)
    exact maps_principal Z stage lower pr em ((adj _ _).mp xu).2 px pq qy ▸ xu
  intro J s q p y x qp qy px
  obtain_dep ⟨u,hu,yu⟩ := sc.1.2.2 _ (lower.2.2.2.1.output_mem_of_pairMember qy)
  have op := (stage.1.1 _).mp ((stage.2.2.1.1 _).mp hu).1
  have pull := ((em.2.1 _ _).mp ((rule _ _).mp yu).2).2
  have pu := section_principal Z od pr s qp (lower.2.2.2.2 _ _ qy) op pull
  exact pu.unique_l zf (stage.2.2.2.2 _ _ px) ▸ yu

theoremₛ principal_square {C' : M.Domain} (m : OnPrincipals_d M F G f g)
    (low : Composite_d M L G H) (high : Composite_d M I F K) (pg : fn g U Y) (fi : fn I C' C)
    (fg : fn G D Y)
    (square : ∀ p x q y, ent p x I → ent p q h → ent x y f → ent q y L) (pf : fn f C D)
    (px : ent p x K) (pq : ent p q h) (xy : ent x y g) :
    ent q y H := by
  obtain_dep ⟨a,pa,ax⟩ := (high _ _).mp px
  obtain_dep ⟨b,hb,ab⟩ := pf.2.2 _ (fi.output_mem_of_pairMember pa)
  obtain_dep ⟨u,_,bu⟩ := fg.2.2 _ hb
  obtain rfl := pg.1.2 _ _ _ xy (m _ _ _ _ ab ax bu)
  exact (low _ _).mpr ⟨b,square _ _ _ _ pa pq ab,bu⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
