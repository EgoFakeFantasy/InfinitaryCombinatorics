import Formalizations.UniversalNull.OrbitEmbedding
import Formalizations.UniversalNull.CompleteImage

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
    (part : ∀ y, M.mem y E ↔ M.mem y Q ∧ y ≠ z)
    (im : ∀ y, M.mem y Q ↔ ∃ x, ent x y F)
variable (act : Action_d pairs B T G I) (big : Action_d pairs A R H U)
variable (orbit : OrbitMap_d pairs G H F)
    (lower : ∀ x, M.mem x I → x ≠ o → M.mem x W)
    (top : ∀ x, M.mem x f ↔ M.mem x A ∧ x ≠ z) (fixed : M.MemberSubset Y U)

include hw src dst hom inj base im act big orbit lower top fixed in
theoremₛ orbit_rectangle_speed (old : Old_d pairs A R z Q)
    (rect : ∀ p, M.mem p f → ∃ q, M.mem q Q ∧ ∃ v, M.mem v U ∧ ∃ m,
      BooleanZF.Meet_d pairs A R q v m ∧ m ≠ z ∧ ent m p R) :
    KeepsFast_d M w d T W f R Y F := by
  obtainₛ E,pos := ⟪x ∈ Q | ¬ x = z⟫
  obtain_dep ⟨X,sub,speed⟩ := equivariant_speed Z src dst hom inj base pos im act big orbit lower
  exact rectangle_speed Z hw dst big top fixed old
    (fun _ h _ r => orbit_stable Z im orbit h r) pos sub speed rect

include hw dst big top fixed in
theoremₛ orbit_limit_speed
    (dense : ∀ p, M.mem p f → ∃ B V G I E X j h,
      BooleanZF.Cba_d pairs B V z ∧ Action_d pairs B V G I ∧
      (∀ x, M.mem x E ↔ M.mem x B ∧ x ≠ z) ∧
      (∀ x, M.mem x I → x ≠ z → M.mem x X) ∧
      BooleanZF.Cbh_d pairs B V z A R z j ∧ (∀ x y t, ent x t j → ent y t j → x = y) ∧
      OrbitMap_d pairs G H j ∧ KeepsFast_d M w d T W E V X h ∧
      (∀ x, M.mem x d → ∃ y, M.mem y E ∧ ent x y h) ∧
      (∀ x y t, M.mem x d → M.mem y E → ent x y h → ent y t j → ent x t F) ∧
      (∀ x y t, ent x t F → ent x y F → t = y) ∧
      ∃ q b, ent b q j ∧ q ≠ z ∧ ent q p R) :
    KeepsFast_d M w d T W f R Y F := by
  apply limit_speed Z hw dst big top fixed
  intro p hp
  obtain_dep ⟨B,V,G,I,E,X,j,h,src,act,base,lower,hom,inj,orbit,speed,total,comm,
    unique,q,b,bq,nq,qp⟩ := dense _ hp
  obtainₛ Q,img := ⟪ranₛ(j)⟫ via hom.function.1, hom.function.2.1
  obtainₛ P,pos := ⟪x ∈ Q | ¬ x = z⟫
  obtain_dep ⟨L,low,through⟩ :=
    equivariant_speed Z src dst hom inj base pos img act big orbit lower
  refine ⟨Q,P,L,F,complete_image Z src dst hom img,
    fun _ h _ r => orbit_stable Z img orbit h r,pos,low,keeps_fast_comp Z speed through ?_,
    fun _ _ _ _ r => r,q,(pos _).mpr ⟨(img _).mpr ⟨b,bq⟩,nq⟩,qp⟩
  intro x y hx _
  refine ⟨?_,fun ⟨a,ha,xa,ay⟩ => comm _ _ _ hx ha xa ay⟩
  intro xy
  obtain_dep ⟨a,ha,xa⟩ := total _ hx
  obtain_dep ⟨r,_,ar⟩ := hom.function.2.2 _ ((base _).mp ha).1
  exact ⟨a,ha,xa,unique _ _ _ (comm _ _ _ hx ha xa ar) xy ▸ ar⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
