import Formalizations.UniversalNull.AdjointProjection
import Formalizations.UniversalNull.ReadAcross
import Formalizations.UniversalNull.FastTransport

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
open Support Insertion Compression
variable {Φ Ψ Λ : M.Domain} (src : BooleanZF.Cba_d pairs B T o) (dst : BooleanZF.Cba_d pairs A R z)
    (hom : BooleanZF.Cbh_d pairs B T o A R z F) (inj : ∀ x y t, ent x t F → ent y t F → x = y)
    (base : ∀ x, M.mem x d ↔ M.mem x B ∧ x ≠ o)
    (top : ∀ x, M.mem x f ↔ M.mem x A ∧ x ≠ z)

include src dst hom inj base top in
theoremₛ projection_speed (low : ∀ y, M.mem y Y → ∃ x, M.mem x X ∧ ent x y F) :
    KeepsFast_d M w d T X f R Y F := by
  obtain_dep ⟨P,pr,adj⟩ := positive_projection Z src dst hom inj base top
  have represented y (hy : M.mem y Y) : ∃ x, M.mem x X ∧
      ∀ p a, M.mem p f → ent p a P → (ent p y R ↔ ent a x T) := by
    obtain_dep ⟨x,hx,xy⟩ := low _ hy
    exact ⟨x,hx,fun _ _ _ pa => ((adj _ _).mp pa).2.2.2 _ _ xy⟩
  intro C K sent speed H l hl p hp
  obtain_dep ⟨J,law⟩ := says_across Z represented H
  obtain_dep ⟨a,ha,pa⟩ := pr.1.2.2 _ hp
  obtain_dep ⟨b,hb,ba,test⟩ := speed J _ hl _ ha
  obtain_dep ⟨q,hq,qp,qb⟩ := pr.2.2.2 _ _ pa _ hb ba
  refine ⟨q,hq,qp,?_⟩
  rcases test with ⟨n,hn,no⟩ | ⟨n,hn,nl,j,hj,i,hi,ij,⟨x,hx,bx,ans⟩,yes⟩
  · refine .inl ⟨n,hn,?_⟩
    intro r hr rq i hi ri
    obtain_dep ⟨a',ha',ra⟩ := pr.1.2.2 _ hr
    exact no _ ha' (pr.2.2.1 _ _ _ _ ra qb rq) i hi ((law _ _ _ _ hr ra).mp ri)
  obtain ⟨xb,nx⟩ := (base _).mp hx
  obtain_dep ⟨y,hy,xy⟩ := hom.function.2.2 _ xb
  have yf := (top _).mpr ⟨hy,fun eq => nx (inj _ _ _ xy (eq.symm ▸ hom.zero))⟩
  exact .inr ⟨n,hn,nl,j,hj,i,hi,ij,⟨y,yf,(((adj _ _).mp qb).2.2.2 _ _ xy).mpr bx,
    (sent _ yf _ _).mpr ⟨x,hx,xy,ans⟩⟩,(law _ _ _ _ hq qb).mpr yes⟩

include src dst hom inj base top in
theoremₛ project_composite (speed : KeepsFast_d M w e V U d T X G)
    (low : ∀ y, M.mem y Y → ∃ x, M.mem x X ∧ ent x y F)
    (sub : ∀ x y, M.mem x e → ent x y G → M.mem y d)
    (comp : Composite_d M G F H) :
    KeepsFast_d M w e V U f R Y H := by
  apply keeps_fast_comp Z speed (projection_speed Z src dst hom inj base top low)
  intro x y hx _
  refine (comp _ _).trans ⟨?_,fun ⟨p,_,xp,py⟩ => ⟨p,xp,py⟩⟩
  exact fun ⟨p,xp,py⟩ => ⟨p,sub _ _ hx xp,xp,py⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
