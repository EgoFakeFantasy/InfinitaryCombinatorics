import Formalizations.UniversalNull.PetalFork
import Formalizations.UniversalNull.LowerReadings

/-! If two copies have identical images at a common extension, take the base to be the whole first copy. A fork cannot occur in this case. -/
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
variable {θ θ₀ θ₁ Δ Λ Γ Ψ Φ Ω Θ : M.Domain}
variable (oc : M.IsOrdinal c) (sk : M.IsCardinalSuccessor pairs k a)
open Forest Insertion

variable (sys : Fibres M B R B D S)
    (hs : M.mem s D) (ht : M.mem t D) (he : M.mem e D) (es : ent e s S) (et : ent e t S)

include sys hs he in
theoremₛ diagonal_twins (copy : M.IsSetBijectionFromTo pairs I s t)
    (iso : ∀ p q x y, ent p x I → ent q y I → (ent p q R ↔ ent x y R))
    (lift : LowerCopy_d M e R s e) (same : ∀ p q, ent p q I → SameBelow_d M e R p q) :
    ∃ G, TwinProjection_d pairs s t e s R I G ∧ (∀ p, M.mem p s → ent p p G) ∧
      ¬ Fork_d M s s R G := by
  obtainₛ G,fg,law := ⟪p ∈ s ↦ x ∈ s | x = p⟫ using pairs
  have id p (hp : M.mem p s) := (law _ _).mpr ⟨hp,rfl⟩
  have eq p x (px : ent p x G) : x = p := ((law _ _).mp px).2
  have tr {x y z} (hx : M.mem x e) (hy : M.mem y s) (hz : M.mem z s) :=
    sys.order.trans x y z (sys.inside _ he _ hx).1 (sys.inside _ hs _ hy).1 (sys.inside _ hs _ hz).1
  have get x (hx : M.mem x s) : ∃ y, M.mem y e ∧ ent y x R ∧ SameBelow_d M e R x y := by
    obtain_dep ⟨y,hy,read⟩ := lift _ hx
    exact ⟨y,hy,(read _ hy).mpr ((sys.localOrder he).refl _ hy),read⟩
  refine ⟨G,⟨copy,fg,fun _ _ _ _ _ _ px qy => iso _ _ _ _ px qy,?_,?_⟩,id,?_⟩
  · intro p hp x y px py a ha test
    obtain rfl := eq _ _ py
    exact test.elim (fun h => h) (same _ _ px _ ha).mpr
  · intro p hp q hq r x y qr px qy z hz zx zy
    obtain rfl := eq _ _ px
    obtain rfl := eq _ _ qy
    obtain_dep ⟨l,hl,lz,read⟩ := get _ hz
    refine ⟨l,hl,tr hl hz hp lz zx,(same _ _ qr _ hl).mp (tr hl hz hq lz zy),?_⟩
    intro d hd dz
    obtain_dep ⟨m,hm,md,_⟩ := get _ hd
    exact ⟨m,hm,(read _ hm).mp (tr hm hd hz md dz),md⟩
  apply no_fork (fun p hp => ⟨p,hp,id _ hp⟩)
  intro p q x y px qy xy
  obtain rfl := eq _ _ px
  obtain rfl := eq _ _ qy
  exact xy

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
