import Formalizations.UniversalNull.StarExtension
import Formalizations.UniversalNull.FibreTest
import Formalizations.UniversalNull.TaggedBranch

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
variable (sys : Fibres M B R B D S) (hu : M.mem u D)
variable {Ψ Ω : M.Domain → Prop} (dst : Cond_order_d M C K C)
    (reg : Reg_map_d M C K C u R B G) (starGen : Generic_d M C K C Ψ)
local_alias "Star" => extension_l M zf C K C Ψ
local_alias "Ult" => extension_l M zf B R B Ω
variable (gen : Generic_d M B R B Ω) (same : ∀ x y, ent x y G → (Ψ x ↔ Ω y))
    (gb : Ω b) (ι : M.Domain → (Ult).Domain) (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))

open Forest
variable (hd : M.mem d D) (rel : ∀ x y, ent x y V ↔ M.mem x d ∧ M.mem y d ∧ ent x y R)
include Z sys hu reg starGen gen same hd rel in
theoremₛ star_projects {Γ : M.Domain → Prop} (gmid : Generic_d M d V d Γ)
    (first : First_generic_d M d V Ψ = Γ)
    (proj : ∀ x y q l, ent x y G → KPair_d M x q l → ent y q R) :
    ∀ q, M.mem q d → (Ω q ↔ Γ q) := by
  have sub : ∀ q, Γ q → M.mem q d ∧ Ω q := by
    intro q gq
    rw [←first] at gq
    obtain_dep ⟨hq,x,p,l,gx,xp,pq⟩ := gq
    obtain_dep ⟨y,xy⟩ := reg.total x (starGen.proper _ gx).1 (starGen.proper _ gx).2
    have gy := (same x y xy).mp gx
    have hy := (sys.inside _ hu _ (reg.domain _ _ xy).2.2.1).1
    have hp := (sys.inside _ hd p ((rel _ _).mp pq).1).1
    have hq' := (sys.inside _ hd _ hq).1
    exact ⟨hq,gen.upward _ _ gy hq'
      (sys.order.trans _ _ _ hy hp hq' (proj _ _ _ _ xy xp) ((rel _ _).mp pq).2.2)⟩
  obtain_dep ⟨q,gq⟩ := gmid.inhabited
  have g := sys.isolate Z hd rel (sys.local_generic Z hd gen ⟨q,sub q gq⟩)
  intro v hv
  exact ⟨fun h => (compare_generics Z (sys.restricted_order Z hd rel) gmid g sub v).mpr ⟨hv,h⟩,
    fun h => (sub v h).2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
