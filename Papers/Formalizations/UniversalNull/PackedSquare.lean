import Formalizations.UniversalNull.TrackSquare

/-! The Fubini isomorphism commutes with changing the base. Rigidity is used on the iterated side. -/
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
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z₂ A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
    (split : BitSplit_d pairs w h l)
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ G₀ F₀ k₀ D₀ V₀ Φ₀ Ψ₀ I₀ J₀ z₀ : M.Domain}
    (bs₀ : BooleanStage_d pairs B₀ R₀)
    (old : RandomStage_d pairs w P B₀ R₀ b₀ K₃ H₀ z₀ A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ D₀ V₀ F₀ G₀ k₀ Ψ₀ Φ₀)
    (pos : PositivePart_d M D₀ V₀ z₀ I₀ J₀)
    (path : InputPath_d pairs D₀ V₀ z₀ Φ₀ Ψ₀ D V z Φ Ψ Δ g)
variable {K₄ H₄ A₄ T₄ t₄ W₄ C₄ S₄ c₄ f₄ D₄ V₄ F₄ E₄ k₄ Ψ₄ Φ₄ b₄ z₄ r₄ g₄ Δ₄ : M.Domain}
    (old₂ : RandomStage_d pairs w P I₀ J₀ b₄ K₄ H₄ z₄ A₄ T₄ t₄ W₄ C₄ S₄ c₄ f₄ D₄ V₄ F₄ E₄ k₄ Ψ₄ Φ₄)
    (path₂ : InputPath_d pairs D₄ V₄ z₄ Φ₄ Ψ₄ D₂ V₂ z₂ Φ₂ Ψ₂ Δ₄ g₄)
    (hom : Cbh_d pairs D V z D₂ V₂ z₂ r) (bij : M.IsSetBijectionFromTo pairs r D D₂)
    (act : PackedActs_d M w P h l Φ Ψ Φ₂ Ψ₂ r)
    (hom₀ : Cbh_d pairs D₀ V₀ z₀ D₄ V₄ z₄ r₄) (bij₀ : M.IsSetBijectionFromTo pairs r₄ D₀ D₄)
    (act₀ : PackedActs_d M w P h l Φ₀ Ψ₀ Φ₄ Ψ₄ r₄)

include hw py onto bs stage part stage₂ split bs₀ old pos path old₂ path₂ hom bij act hom₀ bij₀ act₀ in
theoremₛ packed_natural (leg : ∀ i j, ent i j Δ₄ → ent i j g) (xu : ent x u r₄)
    (xv : ent x v g) (vy : ent v y r) : ent u y g₄ := by
  have st := old
  have st₂ := old₂
  have last := stage₂
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_,_,map,_⟩ := st
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba₄,_,_,map₄,ff₄,_⟩ := st₂
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,dst,_,_,map₂,_⟩ := last
  obtain_dep ⟨s,sh,_,rev⟩ := inverse_complete Z ba ba₄ hom₀ bij₀
  obtain_dep ⟨H,fh,ch⟩ := compose_graph Z path.1 hom
  have hh := compose_complete Z path.1 hom ch fh
  obtain_dep ⟨Q,fq,cq⟩ := compose_graph Z sh hh
  have gen := stage_generated Z hw py ba pos old₂ enum onto
  suffices Q = g₄ from this ▸ (cq u y).mpr ⟨x,(rev _ _).mpr xu,(ch _ _).mpr ⟨v,xv,vy⟩⟩
  apply rigid_input Z gen dst (compose_complete Z sh hh cq fq) path₂.1
  · intro i j ij t jt
    obtain_dep ⟨m,prev⟩ := single_track Z hw py enum onto bs₀ old split
    obtain_dep ⟨n,track⟩ := single_track Z hw py enum onto bs stage split
    obtain_dep ⟨a,ha,ia⟩ := prev.1.function.2.2 _ ((pos.1 i).mp (ff₄.input_mem_of_pairMember ij)).1
    have aj := track_in_split Z hw py enum onto bs₀ old pos old₂ split hom₀ bij₀ act₀ prev _ _ _ ia ij
    obtain_dep ⟨b,d,ib,bd,jd⟩ := path₂.2.1 _ _ ij
    obtain_dep ⟨c,_,ac⟩ := path.1.function.2.2 _ ha
    have bc := track_natural Z hw py enum onto stage bs₀ old path split.1.1 prev track _ _ _ _ ia (leg i b ib) ac
    have cd := track_in_split Z hw py enum onto bs stage part stage₂ split hom bij act track _ _ _ bc bd
    have eq := fq.1.2 _ _ _ ((cq _ _).mpr ⟨a,(rev _ _).mpr aj,(ch _ _).mpr ⟨c,ac,cd⟩⟩) jt
    exact eq ▸ jd
  intro U j uj t jt
  obtain_dep ⟨Y,pull⟩ := bit_pull Z w P l U
  obtain_dep ⟨a,_,ya⟩ := map.1 _ (bit_clopen Z hw py split.2.1.1 pull (map₄.2 _ _ uj).1)
  obtain_dep ⟨c,yc,ac⟩ := path.2.2 _ _ ya
  obtain_dep ⟨d,ud,jd⟩ := path₂.2.2 _ _ uj
  have aj := act₀.2.2 _ _ _ _ pull uj ya
  have cd := act.2.2 _ _ _ _ pull ud yc
  have eq := fq.1.2 _ _ _ ((cq _ _).mpr ⟨a,(rev _ _).mpr aj,(ch _ _).mpr ⟨c,ac,cd⟩⟩) jt
  exact eq ▸ jd

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
