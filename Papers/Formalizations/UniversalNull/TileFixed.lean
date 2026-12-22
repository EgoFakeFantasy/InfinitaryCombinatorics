import Formalizations.UniversalNull.TileSaturation

/-! Identify the full fixed algebra of the product, including its bottom element, with the image of the completed lower product. -/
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

include left alg part stage raw co sec op act fix raw' motion path in
theoremₛ saturated_fixed_tile (hu : M.mem u B) (sat : Saturated_d M n u) : M.mem u U' := by
  refine (motion.2.2.2.2.2.1.2.2.2.2 _).mpr ⟨hu,?_⟩
  intro δ hδ
  obtain_dep ⟨γ,gd⟩ := (motion.2.1 _).mp hδ
  obtain_dep ⟨hγ,m,am,first,second,aut,read⟩ := (motion.2.2.1 _ _).mp gd
  apply move_by_points Z stage am aut read hu hu
  intro p q pq
  obtain ⟨hp,hq⟩ := am.domain _ _ pq
  obtain_dep ⟨x,hx,px⟩ := raw.1.2.2 _ hp
  obtain_dep ⟨y,hy,qy⟩ := raw.1.2.2 _ hq
  obtain_dep ⟨a,_,pa⟩ := raw'.1.2.2 _ hp
  obtain_dep ⟨b,_,qb⟩ := raw'.1.2.2 _ hq
  have ab := second _ _ _ _ pq pa qb
  subst b
  obtain_dep ⟨i,_,xi⟩ := left.1.2.2 _ hx
  obtain_dep ⟨r,_,yr⟩ := left.1.2.2 _ hy
  have ir := fixed_projection Z left alg part sec op act fix hγ (first _ _ _ _ pq px qy) xi yr
  subst r
  obtain_dep ⟨t,key⟩ := (pairs).total i a
  have pt := (path _ _).mpr ⟨hp,x,a,i,pair_of_coords co px pa,xi,key⟩
  have qt := (path _ _).mpr ⟨hq,y,a,i,pair_of_coords co qy qb,yr,key⟩
  exact ⟨sat _ _ _ pt qt,sat _ _ _ qt pt⟩

include left alg part stage raw co sec op act raw' base other ordQ tiles full motion path in
theoremₛ tile_fixed_range {R₂ : M.Domain}
    (emb : Embedding_d pairs X n A₂ R₂ o B H v V)
    (cut : ∀ y, M.mem y Y ↔ M.mem y A₂ ∧ y ≠ o)
    (rule : ∀ y x, ent y x σ ↔ M.mem y Y ∧ ent y x v) :
    U' = V ∧ ∀ x, M.mem x E → (M.mem x U' ↔ ∃ i, ent i x σ) := by
  have sub i x (ix : ent i x I) : M.mem x U :=
    (full _ (sec.1.output_mem_of_pairMember ix)).mpr ⟨i,ix⟩
  have eq := Z.1.eq_of_same_members U' V fun u =>
    (show M.mem u U' ↔ M.mem u V from
      ⟨fun hu => (emb.2.2.2.2.1 _).mpr ⟨((motion.2.2.2.2.2.1.2.2.2.2 _).mp hu).1,
        tile_saturated Z left alg part stage raw co sec op act raw' base other ordQ tiles full motion path hu⟩,
       fun hv => saturated_fixed_tile Z left alg part stage raw co sec op act sub raw' motion path
         ((emb.2.2.2.2.1 _).mp hv).1 ((emb.2.2.2.2.1 _).mp hv).2⟩)
  refine ⟨eq,?_⟩
  intro x hx
  rw [eq,emb.2.2.2.1 _]
  constructor
  · rintro ⟨i,ix⟩
    refine ⟨i,(rule _ _).mpr ⟨(cut _).mpr ⟨emb.1.function.input_mem_of_pairMember ix,?_⟩,ix⟩⟩
    intro e
    subst i
    exact ((stage.2.2.1.1 _).mp hx).2 (emb.1.function.1.2 _ _ _ ix emb.1.zero)
  rintro ⟨i,ix⟩
  exact ⟨i,((rule _ _).mp ix).2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
