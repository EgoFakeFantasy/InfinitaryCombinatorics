import Formalizations.UniversalNull.InputIso

/-! Extend a change of the base to full random inputs. The square holds for zero columns too. -/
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
open RandomInput BooleanZF
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
    (split : BitSplit_d pairs w h l)
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ G₀ F₀ k₀ D₀ V₀ Φ₀ Ψ₀ I₀ J₀ Δ₄ : M.Domain}
    (bs₀ : BooleanStage_d pairs B₀ R₀)
    (old : RandomStage_d pairs w P B₀ R₀ b₀ K₃ H₀ z A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ D₀ V₀ F₀ G₀ k₀ Ψ₀ Φ₀)
    (pos : PositivePart_d M D₀ V₀ z I₀ J₀)
    (path : InputPath_d pairs D₀ V₀ z Φ₀ Ψ₀ D V z Φ Ψ Δ g)
    (leg : ProjectSection_d pairs I J I₀ J₀ q Δ₄)
    (res : ∀ i j, ent i j Δ₄ → ent i j g)
variable (grid : Prefix.Bits_d M w L O o e)
variable {α₁ : M.Domain}
open Prefix
variable {Γ Γ₁ π i₁ j₁ k₁ u₂ v₂ : M.Domain}
variable (back : ∀ s i x y, ent s i π → ent i x Φ₀ → ent s y Φ → ent y x q)
variable {Γ₀ x₁ y₁ v₁ : M.Domain}
open Compression
variable {Ξ₀ Ξ₁ Υ Ξ ι : M.Domain}

include hw py stage onto old in
theoremₛ input_copy (src : Cba_d pairs Y₀ L z) (pp₀ : PositivePart_d M Y₀ L z B₀ R₀)
    (dst : Cba_d pairs Y T₁ z) (pp : PositivePart_d M Y T₁ z B R)
    (hom : Cbh_d pairs Y₀ L z Y T₁ z h) (bij : M.IsSetBijectionFromTo pairs h Y₀ Y)
    (col₀ : ColumnMap_d pairs Y₀ L z D₀ V₀ z f₀ j₁) (col : ColumnMap_d pairs Y T₁ z D V z f j) :
    ∃ g, Cbh_d pairs D₀ V₀ z D V z g ∧ M.IsSetBijectionFromTo pairs g D₀ D ∧
      (∀ p q x y, ent p q h → ent p x j₁ → ent q y j → ent x y g) ∧
      ∀ U x y, ent U x Ψ₀ → ent U y Ψ → ent x y g := by
  obtain_dep ⟨I,J,part⟩ := positive_part Z D V z
  obtain_dep ⟨I₀,J₀,pos⟩ := positive_part Z D₀ V₀ z
  obtain_dep ⟨Δ,g,path,bg,ff,rule⟩ :=
    input_iso Z hw py enum onto stage part old pos src pp₀ dst pp hom bij
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cm,cols,_⟩ := st
  refine ⟨g,path.1,bg,?_,?_⟩
  · intro p q x y pq px qy
    by_cases e : p = z
    · subst p
      have ez := hom.function.1.2 _ _ _ pq hom.zero
      subst q
      have ex := col₀.1.1.1.2 _ _ _ px col₀.2.1
      have ey := col.1.1.1.2 _ _ _ qy col.2.1
      subst x
      subst y
      exact path.1.zero
    have hp := (pp₀.1 _).mpr ⟨hom.function.input_mem_of_pairMember pq,e⟩
    have pd := (rule _ _).mpr ⟨hp,pq⟩
    obtain_dep ⟨r,t,pr,rt,xt⟩ := path.2.1 _ _ (principal_input_column Z src pp₀ old col₀ hp px)
    have eq := ff.1.2 _ _ _ pr pd
    subst r
    exact cols.1.2 _ _ _ rt (principal_input_column Z dst pp stage col
      (ff.output_mem_of_pairMember pd) qy) ▸ xt
  intro U x y ux uy
  obtain_dep ⟨t,ut,xt⟩ := path.2.2 _ _ ux
  exact (cm.2 _ _ ut).2.2.1 _ uy ▸ xt

theoremₛ compose_copy (one : Cbh_d pairs A R z B S z f) (first : M.IsSetBijectionFromTo pairs f A B)
    (two : Cbh_d pairs B S z C T z g) (last : M.IsSetBijectionFromTo pairs g B C) :
    ∃ h, Cbh_d pairs A R z C T z h ∧ M.IsSetBijectionFromTo pairs h A C ∧ Composite_d M f g h := by
  obtain_dep ⟨h,fh,comp⟩ := compose_graph Z one two
  refine ⟨h,compose_complete Z one two comp fh,⟨⟨fh,?_⟩,?_⟩,comp⟩
  · exact fun _ _ _ => compose_mono comp first.1.2 last.1.2
  intro y hy
  obtain_dep ⟨x,hx,xy⟩ := last.2 _ hy
  obtain_dep ⟨p,hp,px⟩ := first.2 _ hx
  exact ⟨p,hp,(comp _ _).mpr ⟨x,px,xy⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
