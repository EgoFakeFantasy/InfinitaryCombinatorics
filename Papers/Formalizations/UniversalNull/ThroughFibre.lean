import Formalizations.UniversalNull.NamedArrows
import Formalizations.UniversalNull.LowerReadings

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
variable (en : ∀ d, M.mem d D → ∀ p, M.mem p d → M.mem p B)
    (apart : ∀ d e, M.mem d D → M.mem e D → ∀ p, M.mem p d → M.mem p e → d = e)
    (self : ∀ d, M.mem d D → ent d d S)
    (trans : ∀ f e d, M.mem f D → M.mem e D → M.mem d D → ent f e S → ent e d S → ent f d S)
variable (named : NamedPoints_d M D N) (law : ∀ p q, ent p q R ↔ PointsBelow_d M D S V N p q)
    (he : M.mem e D) (hd : M.mem d D) (ed : ent e d S)
variable (sys : Fibres M B R B D S) (hf : M.mem f D) (fe : ent f e S)

include sys apart law he hd ed in
theoremₛ retain_in (hp : M.mem p d) :
    ∃ q, M.mem q e ∧ Retains_d M N q p := by
  obtain_dep ⟨x,hx,xp⟩ := sys.lift _ _ he hd ed _ hp
  obtain_dep ⟨_,q,hq,qp,_⟩ := (point_order_at apart law he hd hx hp).mp xp
  exact ⟨q,hq,qp⟩

include sys apart law named he hd ed hf fe in
theoremₛ through_fibre : LowerCopy_d M f R d e := by
  intro p hp
  obtain_dep ⟨q,hq,qp⟩ := retain_in apart law he hd ed sys hp
  obtain_dep ⟨r,hr,rq⟩ := retain_in apart law hf he fe sys hq
  have fd := sys.trans _ _ _ hf he hd fe ed
  exact ⟨q,hq,fun x hx => (retained_order apart named law hf hd fd hp hr
    (fun i pi' => rq _ (qp _ pi')) hx).trans
      (retained_order apart named law hf he fe hq hr rq hx).symm⟩

include Z sys apart law named he hf fe in
theoremₛ fibre_image :
    ∃ Y, M.MemberSubset Y f ∧ LowerCopy_d M f R e Y ∧ LowerCopy_d M f R Y e := by
  obtainₛ Y,cut := ⟪y ∈ f | ∃ x ∈ e, sameBelow_sat_l(f,R,x,y)⟫
  refine ⟨Y,fun _ h => ((cut _).mp h).1,?_,?_⟩
  · intro x hx
    obtain_dep ⟨y,hy,same⟩ :=
      through_fibre apart named law hf he fe sys hf (sys.self _ hf) _ hx
    exact ⟨y,(cut _).mpr ⟨hy,x,hx,same⟩,same⟩
  intro y hy
  obtain_dep ⟨_,x,hx,same⟩ := (cut _).mp hy
  exact ⟨x,hx,fun p hp => (same p hp).symm⟩

theoremₛ lower_compose (left : LowerCopy_d M f R d e)
    (right : LowerCopy_d M f R e X) : LowerCopy_d M f R d X := by
  intro p hp
  obtain_dep ⟨q,hq,pq⟩ := left _ hp
  obtain_dep ⟨x,hx,qx⟩ := right _ hq
  exact ⟨x,hx,fun y hy => (pq _ hy).trans (qx _ hy)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
