import Formalizations.UniversalNull.PreparationFibres
import Formalizations.UniversalNull.TaggedTop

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

section
variable (M : Structure.{u})

/-- Every name of the old condition is also a name of its image. -/
set_predicate Retains_d / retains_m (N p q) in M :=
  ⟪∀ i, entry_sat_l(q,i,N) → entry_sat_l(p,i,N)⟫

set_predicate PointsBelow_d / pointsBelow_m (D S V N p q) in M :=
  ⟪∃ e ∈ D, ∃ d ∈ D, p ∈ e ∧ q ∈ d ∧ entry_sat_l(e,d,S) ∧
    ∃ r ∈ e, Retains_d(N,r,q) ∧ entry_sat_l(p,r,V)⟫

set_predicate NamedPoints_d / namedPoints_m (D N) in M :=
  ⟪(∀ d ∈ D, ∀ p ∈ d, ∃ i, entry_sat_l(p,i,N)) ∧
    ∀ d ∈ D, ∀ p ∈ d, ∀ q ∈ d, ∀ i,
      entry_sat_l(p,i,N) → entry_sat_l(q,i,N) → Formula.satisfies_extensionalEq_iff_eq(p,q)⟫
end

include Z en in
theoremₛ point_order (S V N : M.Domain) :
    ∃ R, ∀ p q, ent p q R ↔ PointsBelow_d M D S V N p q := by
  obtainₛ R,_gr,law := ⟪p,q ∈ B | pointsBelow_sat_l(D,S,V,N,p,q)⟫ using pairs
  refine ⟨R,?_⟩
  intro p q
  refine (law _ _).trans ⟨fun h => h.2.2,fun h => ⟨?_,?_,h⟩⟩
  · obtain_dep ⟨e,he,_,_,hp,_⟩ := h
    exact en _ he _ hp
  obtain_dep ⟨_,_,d,hd,_,hq,_⟩ := h
  exact en _ hd _ hq

variable (named : NamedPoints_d M D N) (law : ∀ p q, ent p q R ↔ PointsBelow_d M D S V N p q)
    (he : M.mem e D) (hd : M.mem d D)

include named he hd in
theoremₛ retained_unique (hx : M.mem x e) (hy : M.mem y e) (hp : M.mem p d)
    (xp : Retains_d M N x p) (yp : Retains_d M N y p) : x = y := by
  obtain_dep ⟨i,pi⟩ := named.1 _ hd _ hp
  exact named.2 _ he _ hx _ hy i (xp _ pi) (yp _ pi)

include apart law he hd in
theoremₛ point_order_at (hp : M.mem p e) (hq : M.mem q d) :
    ent p q R ↔ ent e d S ∧ ∃ x, M.mem x e ∧ Retains_d M N x q ∧ ent p x V := by
  refine (law _ _).trans ⟨?_,fun h => ⟨e,he,d,hd,hp,hq,h⟩⟩
  rintro ⟨e',he',d',hd',hp',hq',ed,wit⟩
  obtain rfl := apart _ _ he he' _ hp hp'
  obtain rfl := apart _ _ hd hd' _ hq hq'
  exact ⟨ed,wit⟩

include apart self named law he in
theoremₛ at_owner (hp : M.mem p e) (hq : M.mem q e) : ent p q R ↔ ent p q V := by
  refine (point_order_at apart law he he hp hq).trans
    ⟨?_,fun pq => ⟨self _ he,q,hq,fun _ h => h,pq⟩⟩
  rintro ⟨_,x,hx,xq,px⟩
  obtain rfl := retained_unique named he he hx hq hq xq (fun _ h => h)
  exact px

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
