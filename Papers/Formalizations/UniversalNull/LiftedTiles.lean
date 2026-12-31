import Formalizations.UniversalNull.ColumnTiles
import Formalizations.UniversalNull.CompleteProjection

/-! Lift the finite-rectangle test through any square with the two commutation laws of a full random extension. No density of product rectangles in the upper right corner is used. -/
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
variable {π Ξ : M.Domain}
    (op : Cond_order_d M P W P) (oc : Cond_order_d M C S C)
    (oq : Cond_order_d M Q N Q)
    (pd : Projection_d pairs D V C S π) (sd : Section_d pairs D V C S π Λ)
    (px : Projection_d pairs X T E F μ) (sx : Section_d pairs X T E F μ Ξ)
    (pj : Projection_d pairs X T D V j) (sj : Section_d pairs X T D V j L)
    (low : Tiles_d M P W S N f k α β)
    (comp : Composite_d M π f g) (aux : Composite_d M μ β l)
    (forward : OnPrincipals_d M Λ Ξ Φ L) (back : OnPrincipals_d M Ξ Λ α j)

include pa sa alg part pd sd sx sj forward in
theoremₛ aligned_at_prefix (ps : ent p s j) (sc : ent s x π) (pe : ent p e μ) (ec : ent e y α) :
    x = y := by
  have hx := pd.1.output_mem_of_pairMember sc
  have hy := pa.1.output_mem_of_pairMember ec
  have law i (hi : M.mem i C) : ent x i S ↔ ent y i S := by
    obtain_dep ⟨d,_,id⟩ := sd.1.2.2 _ hi
    obtain_dep ⟨a,ha,ia⟩ := sa.1.2.2 _ hi
    obtain_dep ⟨b,_,ab⟩ := sx.1.2.2 _ ha
    have db := forward _ _ _ _ ia id ab
    rw [← sd.2.2 _ _ _ _ sc id,← sa.2.2 _ _ _ _ ec ia,
      ← sj.2.2 _ _ _ _ ps db,← sx.2.2 _ _ _ _ pe ab]
  have ord := part_order Z alg (fun _ h => h) part
  exact alg.order.antisymm _ _ ((part.1 _).mp hx).1 ((part.1 _).mp hy).1
    ((part.2 _ _).mp ((law _ hy).mpr (ord.refl _ hy))).2.2
    ((part.2 _ _).mp ((law _ hx).mp (ord.refl _ hx))).2.2

include side pa pb sa alg part oc oq pd sd px sx pj sj low comp aux forward back in
theoremₛ lifted_tiles : Tiles_d M P W V N g k j l := by
  constructor
  · intro p s q ps pq
    obtain_dep ⟨e,pe,eq⟩ := (aux _ _).mp pq
    obtain_dep ⟨x,_,sx'⟩ := pd.1.2.2 _ (pj.1.output_mem_of_pairMember ps)
    obtain_dep ⟨y,_,ey⟩ := pa.1.2.2 _ (px.1.output_mem_of_pairMember pe)
    obtain rfl := aligned_at_prefix Z pa sa alg part pd sd sx sj forward ps sx' pe ey
    obtain_dep ⟨i,yi,qi⟩ := low.1 _ _ _ ey eq
    exact ⟨i,(comp _ _).mpr ⟨_,sx',yi⟩,qi⟩
  intro s q i t r si qt hr ri rt
  obtain_dep ⟨x,sx',xi⟩ := (comp _ _).mp si
  obtain_dep ⟨e,a,d,ea,ed,ax,dq⟩ := low.2 _ _ _ _ _ xi qt hr ri rt
  have ha := pa.1.output_mem_of_pairMember ea
  obtain_dep ⟨u,_,us,ua⟩ := pd.2.2.2 _ _ sx' _ ha ax
  obtain_dep ⟨b,_,ab⟩ := sd.1.2.2 _ ha
  obtain_dep ⟨z',_,ez⟩ := sx.1.2.2 _ (pa.1.input_mem_of_pairMember ea)
  have ub := (sd.2.2 _ _ _ _ ua ab).mpr (oc.refl _ ha)
  obtain_dep ⟨p,hp,pz,pu⟩ := pj.2.2.2 _ _ (back _ _ _ _ ea ez ab) _
    (pd.1.input_mem_of_pairMember ua) ub
  obtain_dep ⟨v,hv,pv⟩ := px.1.2.2 _ hp
  obtain_dep ⟨b',hb',vb⟩ := pb.1.2.2 _ hv
  have bd := pb.2.2.1 _ _ _ _ vb ed ((sx.2.2 _ _ _ _ pv ez).mp pz)
  exact ⟨p,u,b',pu,(aux _ _).mpr ⟨v,pv,vb⟩,us,oq.trans _ _ _ hb'
    (pb.1.output_mem_of_pairMember ed) (side.1.input_mem_of_pairMember qt) bd dq⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
