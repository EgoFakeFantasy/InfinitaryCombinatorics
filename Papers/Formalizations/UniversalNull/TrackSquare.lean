import Formalizations.UniversalNull.SingleTrack
import Formalizations.UniversalNull.InputPath

/-! Reading a track commutes with a change of Boolean base on the whole completed algebra. -/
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

theoremₛ generator_square (gen : IdleGenerated_d pairs B K Φ D V z Ψ D)
    (dst : Cba_d pairs D₂ V₂ z₂)
    (first : Cbh_d pairs D V z A R a f) (next : Cbh_d pairs A R a D₂ V₂ z₂ g)
    (left : Cbh_d pairs D V z H S b i) (down : Cbh_d pairs H S b D₂ V₂ z₂ j)
    (cols : ∀ p x, ent p x Φ → ∃ u v y, ent x u f ∧ ent x v i ∧ ent u y g ∧ ent v y j)
    (cells : ∀ U x, ent U x Ψ → ∃ u v y, ent x u f ∧ ent x v i ∧ ent u y g ∧ ent v y j) :
    ∀ x u v y, ent x u f → ent x v i → ent u y g → ent v y j := by
  obtain_dep ⟨r,fr,cr⟩ := compose_graph Z first next
  obtain_dep ⟨s,fs,cs⟩ := compose_graph Z left down
  have hr := compose_complete Z first next cr fr
  have hs := compose_complete Z left down cs fs
  have same x (joint : ∃ u v y, ent x u f ∧ ent x v i ∧ ent u y g ∧ ent v y j)
      t (xt : ent x t r) : ent x t s := by
    obtain_dep ⟨u,v,y,xu,xv,uy,vy⟩ := joint
    exact fr.1.2 _ _ _ ((cr _ _).mpr ⟨u,xu,uy⟩) xt ▸ (cs _ _).mpr ⟨v,xv,vy⟩
  have eq := rigid_input Z gen dst hr hs
    (fun _ x px => same x (cols _ _ px)) (fun _ x ux => same x (cells _ _ ux))
  intro x u v y xu xv uy
  obtain_dep ⟨t,xt,ty⟩ := (cs x y).mp (eq ▸ (cr x y).mpr ⟨u,xu,uy⟩)
  exact left.function.1.2 _ _ _ xt xv ▸ ty

include hw py onto stage bs₀ old path in
theoremₛ track_natural (ff : fn h w w) (prev : TrackMap_d pairs w P h D₀ V₀ z₀ Φ₀ Ψ₀ m)
    (track : TrackMap_d pairs w P h D V z Φ Ψ n) :
    ∀ x u v y, ent x u m → ent x v g → ent u y g → ent v y n := by
  obtain_dep ⟨L,U,a,src,part⟩ := bs₀
  have gen := stage_generated Z hw py src part old enum onto
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_,_,map,_⟩ := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,map₀,_⟩ := old
  apply generator_square Z gen ba prev.1 path.1 path.1 track.1
  · intro p x px
    obtain_dep ⟨q,y,_,qy,xy⟩ := path.2.1 _ _ px
    exact ⟨x,y,y,prev.2.2.1 _ _ px,xy,xy,track.2.2.1 _ _ qy⟩
  intro U x ux
  obtain_dep ⟨Y,pull⟩ := bit_pull Z w P h U
  obtain_dep ⟨u,_,yu⟩ := map₀.1 _ (bit_clopen Z hw py ff pull (map₀.2 _ _ ux).1)
  obtain_dep ⟨v,uv,xv⟩ := path.2.2 _ _ ux
  obtain_dep ⟨y,yy,uy⟩ := path.2.2 _ _ yu
  exact ⟨u,v,y,prev.2.2.2 _ _ _ _ pull ux yu,xv,uy,track.2.2.2 _ _ _ _ pull uv yy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
