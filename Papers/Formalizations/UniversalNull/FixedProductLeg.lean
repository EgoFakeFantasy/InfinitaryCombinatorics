import Formalizations.UniversalNull.SectionPair
import Formalizations.UniversalNull.FlatCommutation
import Formalizations.UniversalNull.FixedTileLeg

/-! The group action, full fixed range and compatibility of the two columns on two genuine completions of relative products. -/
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
variable {Φ Ψ Λ Θ u₂ J₀ : M.Domain}
variable (left : Projection_d pairs C S P W f) (side : Projection_d pairs Q N P W k)
    (pa : Projection_d pairs E F C S α) (pb : Projection_d pairs E F Q N β)
    (sa : Section_d pairs E F C S α Φ) (sb : Section_d pairs E F Q N β G)
    (alg : BooleanZF.Cba_d pairs A R z) (part : PositivePart_d M A R z C S)
    (big : BooleanZF.Cba_d pairs B H o) (pos : PositivePart_d M B H o E F)
    (inc : Inclusion_d pairs A R z B H o h)
    (onpos : ∀ x y, M.mem x C → ent x y h → ent x y Φ)
variable (stage : OpenPart_d pairs X T B H o E F Ψ) (ox : Cond_order_d M X T X)
    (raw : Projection_d pairs X T C S j)
variable {R₁ z₁ : M.Domain}
    (grid : Grid_d M C S Q N f k X T) (co : Coords_d M X j l)
    (col : ColumnMap_d pairs A R z B H o j h)
    (col' : ColumnMap_d pairs A₁ R₁ z₁ B H o l g)
    (leg : ∀ x y, ent x y Φ ↔ M.mem x C ∧ ent x y h)
    (leg' : ∀ q d, ent q d G ↔ M.mem q Q ∧ ent q d g)
    (qbase : BooleanZF.Cba_d pairs A₁ R₁ z₁) (qpos : PositivePart_d M A₁ R₁ z₁ Q N)
    (sec : Section_d pairs C S P W f I) (sct : Section_d pairs Q N P W k K)
    (op : Cond_order_d M P W P)
open Support
variable (act : Action_d pairs A R J U) (fix : ∀ i x, ent i x I → M.mem x U)
    (hc : M.mem c C) (top : ∀ x, M.mem x C → ent x c S)
variable {g₀ g₁ g₂ g₃ h₀ h₁ h₂ h₃ : M.Domain}
    (raw' : Projection_d pairs X T Q N l)
    (grp : AutGroup_d M A R J)
local_alias "tm" => TileMotion_d M X T B H j l
variable {P₀ W₀ f₀ J' U' : M.Domain}
    (base : Projection_d pairs C S P₀ W₀ f₀)
    (other : Projection_d pairs Q N P₀ W₀ k)
    (ordQ : Cond_order_d M Q N Q)
    (tiles : Grid_d M C S Q N f₀ k X T)
    (full : ∀ p, M.mem p C → (M.mem p U ↔ ∃ i, ent i p I))
    (motion : TileAction_d pairs w X T B H j l J h G g J' U' Λ)
    (path : OnFirst_d M X f n)
variable {X₀' T₀' o₀ R₂ z₂ j₀ l₀ h' g' : M.Domain}
    (lower : OpenPart_d pairs X₀' T₀' A₂ R₂ z₂ Y O Θ)
    (co₀ : Coords_d M X₀' j₀ l₀)
    (lowCol : ColumnMap_d pairs A₀ V₀ o₀ A₂ R₂ z₂ j₀ h')
    (auxCol : ColumnMap_d pairs A₁ R₁ z₁ A₂ R₂ z₂ l₀ g')
    (basePart : PositivePart_d M A₀ V₀ o₀ P W)
    (lowLeg : ∀ i a, ent i a δ ↔ M.mem i P ∧ ent i a h')
    (auxLeg : ∀ q d, ent q d ρ ↔ M.mem q Q ∧ ent q d g')
    (pn : Projection_d pairs X T X₀' T₀' n)
    (emb : Embedding_d pairs X n A₂ R₂ o B H v V)
    (sc : Section_d pairs E F Y O μ σ)
    (rule : ∀ y x, ent y x σ ↔ M.mem y Y ∧ ent y x v)
variable {I₁ K₁ L₀ α₀ β₀ : M.Domain}
    (ba : BooleanZF.Cba_d pairs A₀ V₀ o₀)
    (bot : Projection_d pairs P W P₀ W₀ g₀) (lowerSec : Section_d pairs P W P₀ W₀ g₀ L₀)
    (op₀ : Cond_order_d M P₀ W₀ P₀) (entry : Section_d pairs C S P₀ W₀ f₀ I₁)
    (common : Section_d pairs Q N P₀ W₀ k K₁)
    (comp : Composite_d M f g₀ f₀) (inner : Composite_d M L₀ I I₁)
    (bottom : ProductStage_d pairs P₀ W₀ A₀ V₀ o₀ P W g₀ A₁ R₁ z₁ Q N k
      X₀' T₀' j₀ l₀ A₂ R₂ z₂ Y O Θ h' α₀ δ g' β₀ ρ)
    (upper : ProductStage_d pairs P₀ W₀ A R z C S f₀ A₁ R₁ z₁ Q N k X T j l B H o E F Ψ h α Φ g β G)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)

include hw left alg part qbase qpos sec act hc top grp base other full basePart ba bot
    op₀ entry common comp inner bottom upper onto in
theoremₛ fixed_product_leg (small : card J w) :
    ∃ J' U' Λ μ σ n v, TileAction_d pairs w X T B H j l J h G g J' U' Λ ∧
      ProjectSection_d pairs E F Y O μ σ ∧ Embedding_d pairs X n A₂ R₂ o B H v U' ∧
      (∀ y x, ent y x σ ↔ M.mem y Y ∧ ent y x v) ∧
      (∀ x, M.mem x E → (M.mem x U' ↔ ∃ i, ent i x σ)) ∧
      OnPrincipals_d M δ Φ I σ ∧ Composite_d M ρ σ G := by
  obtain_dep ⟨flat,co,raw,raw',stage,⟨col,hom,_,_,_,leg⟩,⟨col',_,_,_,sb,leg'⟩,_⟩ := upper
  obtain_dep ⟨mid,co₀,_,_,lower,⟨lowCol,_,_,_,_,lowLeg⟩,⟨auxCol,_,_,_,sa₀,auxLeg⟩,_⟩ := bottom
  have oc := part_order Z alg (fun _ h => h) part
  have op := part_order Z ba (fun _ h => h) basePart
  have oq := part_order Z qbase (fun _ h => h) qpos
  have ox := Insertion.order Z flat oc oq
  have ol := Insertion.order Z mid op oq
  have fix₀ i x (ix : ent i x I₁) : M.mem x U := by
    obtain_dep ⟨a,_,ax⟩ := (inner _ _).mp ix
    exact (full _ (sec.1.output_mem_of_pairMember ax)).mpr ⟨a,ax⟩
  obtain_dep ⟨J',U',Λ,motion⟩ := tile_action Z base other alg part stage ox raw flat co col col'
    leg' entry op₀ act fix₀ hc top raw' grp small hom
  obtain_dep ⟨b,hb,cb⟩ := left.1.2.2 _ hc
  have high p (hp : M.mem p P) : ent p b W := by
    obtain_dep ⟨x,hx,xp⟩ := left.2.1 _ hp
    exact left.2.2.1 _ _ _ _ xp cb (top _ hx)
  obtain_dep ⟨_,_,_,n,_,_,_,_,_,_,_,_,_,_,pn,_,path,_⟩ :=
    common_product Z hw oc op oq left bot other comp mid flat enum onto hb high base sec common
  obtain_dep ⟨μ,σ,v,proj,emb,rule,ran,first,second⟩ := fixed_tile_leg Z left sb alg part stage ox raw
    co col col' leg leg' sec op act raw' base other oq flat full motion path lower co₀ lowCol auxCol
    basePart lowLeg auxLeg pn ol sa₀.1
  exact ⟨J',U',Λ,μ,σ,n,v,motion,proj,emb,rule,ran,first,second⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
