import Formalizations.UniversalNull.CompleteCompose
import Formalizations.UniversalNull.ImageSpeed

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

open BooleanZF

/-- A complete homomorphism whose range is contained in a complete embedding
factors through that embedding. The factor is itself complete. -/
theoremₛ embedding_factor (src : Cba_d pairs B S z) (dst : Cba_d pairs D V z)
    (leg : Cbh_d pairs B S z D V z H) (inj : ∀ x y t, ent x t H → ent y t H → x = y)
    (map : Cbh_d pairs A R z D V z F) (range : ∀ x t, ent x t F → ∃ y, ent y t H) :
    ∃ G, Cbh_d pairs A R z B S z G ∧ ∀ x y, ent x y G ↔ ∃ t, ent x t F ∧ ent y t H := by
  obtainₛ G,fg,read := ⟪x ∈ A ↦ y ∈ B | ∃ t, entry_sat_l(x,t,F) ∧ entry_sat_l(y,t,H)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨t,_,xt⟩ := map.function.2.2 _ hx
    obtain_dep ⟨y,yt⟩ := range x t xt
    exact ⟨y,t,xt,yt⟩
  case unique =>
    rintro x _ y p ⟨t,xt,yt⟩ ⟨v,xv,pv⟩
    exact inj _ _ _ yt ((map.function.1.2 _ _ _ xv xt) ▸ pv)
  case bound =>
    rintro _ _ _ ⟨_,_,yt⟩
    exact leg.function.input_mem_of_pairMember yt
  have rule x y : ent x y G ↔ ∃ t, ent x t F ∧ ent y t H :=
    (read x y).trans ⟨And.right,fun h => by
      obtain_dep ⟨t,xt,yt⟩ := h
      exact ⟨map.function.input_mem_of_pairMember xt,t,xt,yt⟩⟩
  refine ⟨G,⟨⟨fg,(rule _ _).mpr ⟨z,map.zero,leg.zero⟩,?_,?_⟩,?_⟩,rule⟩
  · intro x y m p q r xp yq mr meet
    obtain_dep ⟨a,xa,pa⟩ := (rule _ _).mp xp
    obtain_dep ⟨b,yb,qb⟩ := (rule _ _).mp yq
    obtain_dep ⟨c,mc,rc⟩ := (rule _ _).mp mr
    obtain_dep ⟨l,cut⟩ := src.meet p q (fg.output_mem_of_pairMember xp) (fg.output_mem_of_pairMember yq)
    obtain_dep ⟨t,_,lt⟩ := leg.function.2.2 _ cut.1
    have eq := (leg.meet _ _ _ _ _ _ pa qb lt cut).unique_l pairs dst.order
      (map.meet _ _ _ _ _ _ xa yb mc meet)
    exact inj l r c (eq ▸ lt) rc ▸ cut
  · intro x y p q xp yq neg
    obtain_dep ⟨a,xa,pa⟩ := (rule _ _).mp xp
    obtain_dep ⟨b,yb,qb⟩ := (rule _ _).mp yq
    obtain_dep ⟨l,cut⟩ := src.imp p z (fg.output_mem_of_pairMember xp) src.bot_mem
    obtain_dep ⟨t,_,lt⟩ := leg.function.2.2 _ cut.1
    have eq := (leg.neg _ _ _ _ pa lt cut).unique_l pairs dst.order (map.neg _ _ _ _ xa yb neg)
    exact inj l q b (eq ▸ lt) qb ▸ cut
  intro X x p sub sup xp
  obtain_dep ⟨a,xa,pa⟩ := (rule _ _).mp xp
  obtain ⟨up,least⟩ := map.sup _ _ _ sub sup xa
  constructor
  · intro y q hy yq
    obtain_dep ⟨b,yb,qb⟩ := (rule _ _).mp yq
    exact (embedding_le Z src dst leg inj qb pa).mpr (up _ _ hy yb)
  intro q hq bound
  obtain_dep ⟨b,hb,qb⟩ := leg.function.2.2 _ hq
  apply (embedding_le Z src dst leg inj pa qb).mpr
  apply least b hb
  intro y c hy yc
  obtain_dep ⟨r,_,yr⟩ := fg.2.2 _ (sub _ hy)
  obtain_dep ⟨t,yt,rt⟩ := (rule _ _).mp yr
  have eq := map.function.1.2 _ _ _ yt yc
  exact eq ▸ (embedding_le Z src dst leg inj rt qb).mp (bound _ _ hy yr)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
