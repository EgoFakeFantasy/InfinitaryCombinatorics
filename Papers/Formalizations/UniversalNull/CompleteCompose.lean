import Formalizations.UniversalNull.Coordinates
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
open Forest RandomInput Insertion
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
variable (left : BooleanZF.Cbh_d pairs A R z B S o F)
    (right : BooleanZF.Cbh_d pairs B S o D V b G)
    (comp : Composite_d M F G H)

include left right in
theoremₛ compose_graph : ∃ H, fn H A D ∧ Composite_d M F G H := by
  obtainₛ H,fh,rule := ⟪G ∘ F⟫ via left.function, right.function
  exact ⟨H,fh,fun x y => (rule _ _).trans ⟨And.right,fun ⟨t,xt,ty⟩ =>
    ⟨left.function.input_mem_of_pairMember xt,t,xt,ty⟩⟩⟩

include left right comp in
theoremₛ compose_complete (fh : fn H A D) : BooleanZF.Cbh_d pairs A R z D V b H := by
  refine ⟨⟨fh,(comp _ _).mpr ⟨o,left.zero,right.zero⟩,?_,?_⟩,?_⟩
  · intro x y m p q n xp yq mn meet
    obtain_dep ⟨i,xi,ip⟩ := (comp _ _).mp xp
    obtain_dep ⟨j,yj,jq⟩ := (comp _ _).mp yq
    obtain_dep ⟨l,ml,ln⟩ := (comp _ _).mp mn
    exact right.meet _ _ _ _ _ _ ip jq ln (left.meet _ _ _ _ _ _ xi yj ml meet)
  · intro x y p q xp yq neg
    obtain_dep ⟨i,xi,ip⟩ := (comp _ _).mp xp
    obtain_dep ⟨j,yj,jq⟩ := (comp _ _).mp yq
    exact right.neg _ _ _ _ ip jq (left.neg _ _ _ _ xi yj neg)
  intro X x t sub sup xt
  obtain_dep ⟨y,xy,yt⟩ := (comp _ _).mp xt
  obtainₛ Y,img := ⟪p ∈ B | ∃ q ∈ X, entry_sat_l(q,p,F)⟫
  have subY : M.MemberSubset Y B := fun _ hp => ((img _).mp hp).1
  have mem q p (hq : M.mem q X) (qp : ent q p F) :=
    (img _).mpr ⟨left.function.output_mem_of_pairMember qp,q,hq,qp⟩
  obtain ⟨up,least⟩ := left.sup X x y sub sup xy
  have sy : BooleanZF.Bsup_d pairs B S Y y := by
    refine ⟨left.function.output_mem_of_pairMember xy,?_,?_⟩
    · intro p hp
      obtain_dep ⟨_,q,hq,qp⟩ := (img _).mp hp
      exact up _ _ hq qp
    exact fun l hl high => least l hl (fun q p hq qp => high p (mem _ _ hq qp))
  obtain ⟨upper,last⟩ := right.sup _ _ _ subY sy yt
  constructor
  · intro q r hq qr
    obtain_dep ⟨p,qp,pr⟩ := (comp _ _).mp qr
    exact upper _ _ (mem _ _ hq qp) pr
  intro l hl high
  apply last l hl
  intro p r hp pr
  obtain_dep ⟨_,q,hq,qp⟩ := (img _).mp hp
  exact high _ _ hq ((comp _ _).mpr ⟨p,qp,pr⟩)

include comp in
theoremₛ compose_mono (fmono : ∀ x y t, ent x t F → ent y t F → x = y)
    (gmono : ∀ x y t, ent x t G → ent y t G → x = y)
    (xt : ent x t H) (yt : ent y t H) : x = y := by
  obtain_dep ⟨p,xp,pt⟩ := (comp _ _).mp xt
  obtain_dep ⟨q,yq,qt⟩ := (comp _ _).mp yt
  obtain rfl := gmono _ _ _ pt qt
  exact fmono _ _ _ xp yq

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
