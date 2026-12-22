import Formalizations.UniversalNull.PreparationPlay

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

/-- Each d in D is the positive part of a labelled top, regarded as a
subset of the combined forcing B. S orders the stages. R orders pointed
stages, and also restricts to the original order on every fibre. -/
structure Fibres (M : Structure.{u}) (B R z D S : M.Domain) : Prop where
  order : Cond_order_d M B R z
  self : ∀ d, M.mem d D → Entry_d M d d S
  trans : ∀ f e d, M.mem f D → M.mem e D → M.mem d D →
    Entry_d M f e S → Entry_d M e d S → Entry_d M f d S
  inside : ∀ d, M.mem d D → ∀ x, M.mem x d → M.mem x B ∧ x ≠ z
  located : ∀ x, M.mem x B → x ≠ z → ∃ d, M.mem d D ∧ M.mem x d
  drop : ∀ e d, M.mem e D → M.mem d D → ∀ x y, M.mem x e → M.mem y d →
    Entry_d M x y R → Entry_d M e d S
  lift : ∀ e d, M.mem e D → M.mem d D → Entry_d M e d S →
    ∀ y, M.mem y d → ∃ x, M.mem x e ∧ Entry_d M x y R
  reflect : ∀ e d, M.mem e D → M.mem d D → Entry_d M e d S →
    ∀ x y, M.mem x e → M.mem y d → Cmp_d M B R z x y →
      ∃ r, M.mem r e ∧ Entry_d M r x R ∧ Entry_d M r y R
  project : ∀ e d, M.mem e D → M.mem d D → Entry_d M e d S →
    ∀ x, M.mem x e → ∃ y, M.mem y d ∧
      ∀ p, M.mem p d → Entry_d M p y R → Cmp_d M B R z x p

namespace Fibres
variable (sys : Fibres M B R z D S) (hd : M.mem d D)
include sys hd

theoremₛ localOrder : Cond_order_d M d R z := by
  have sub p (hp : M.mem p d) := (sys.inside d hd p hp).1
  exact ⟨fun p hp => sys.order.refl p (sub p hp),
    fun p q r hp hq hr => sys.order.trans p q r (sub p hp) (sub q hq) (sub r hr),
    fun p hp => sys.order.zero p (sub p hp)⟩

theoremₛ inclusion (id : ∀ x y, ent x y F ↔ M.mem x d ∧ y = x) :
    Reg_map_d M d R z B R z F := by
  refine ⟨fun x hx _ => ⟨x,(id x x).mpr ⟨hx,rfl⟩⟩,?_,?_,?_,?_⟩
  · intro x y xy
    obtain ⟨hx,eqy⟩ := (id x y).mp xy
    subst y
    have h := sys.inside d hd x hx
    exact ⟨hx,h.2,h⟩
  · intro p q x y px qy
    obtain ⟨_,eqx⟩ := (id p x).mp px
    subst x
    obtain ⟨_,eqy⟩ := (id q y).mp qy
    subst y
    exact fun h => h
  · intro p q x y px qy h
    obtain ⟨hp,eqx⟩ := (id p x).mp px
    subst x
    obtain ⟨hq,eqy⟩ := (id q y).mp qy
    subst y
    obtain_dep ⟨r,hr,rp,rq⟩ := sys.reflect d d hd hd (sys.self d hd) p q hp hq h
    exact ⟨r,⟨hr,(sys.inside d hd r hr).2,rp⟩,rq⟩
  intro x hx nz p y py xy
  obtain ⟨hp,eqy⟩ := (id p y).mp py
  subst y
  obtain_dep ⟨e,he,xe⟩ := sys.located x hx nz
  obtain_dep ⟨r,hr,red⟩ := sys.project e d he hd (sys.drop e d he hd x p xe hp xy) x xe
  refine ⟨r,hr,(sys.inside d hd r hr).2,?_⟩
  intro q y qy qr
  obtain ⟨hq,eqy⟩ := (id q y).mp qy
  subst y
  exact red q hq qr

include Z in
theoremₛ local_generic {V : M.Domain → Prop} (gen : Generic_d M B R z V)
    (hit : ∃ p, M.mem p d ∧ V p) : Generic_d M d R z (fun p => M.mem p d ∧ V p) := by
  obtainₛ F,ff,id := ⟪p ∈ d ↦ q ∈ d | q = p⟫ using pairs
  have same : (fun p => M.mem p d ∧ V p) = Pull_generic_d M F V := by
    funext p
    apply propext
    refine ⟨fun h => ⟨p,(id p p).mpr ⟨h.1,rfl⟩,h.2⟩,?_⟩
    rintro ⟨q,pq,hq⟩
    obtain ⟨hp,eqq⟩ := (id p q).mp pq
    subst q
    exact ⟨hp,hq⟩
  rw [same]
  exact reg_generic_l (sys.localOrder hd) sys.order zf (sys.inclusion hd id) gen
    (show ∃ p, Pull_generic_d M F V p by rw [← same]; exact hit)

end Fibres

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
