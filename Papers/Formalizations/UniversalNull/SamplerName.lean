import Formalizations.UniversalNull.ExtensionName
import Formalizations.UniversalNull.SamplerDensity
import Formalizations.UniversalNull.ChartPersistence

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
variable {Γ Ω : M.Domain → Prop}
variable (sys : Fibres M B R B D S)
    (he : M.mem e D) (rel : ∀ p q, ent p q V ↔ M.mem p e ∧ M.mem q e ∧ ent p q R)
    (localGen : Generic_d M e V e Γ)
    (gen : Generic_d M B R B Ω) (matchG : ∀ p, M.mem p e → (Ω p ↔ Γ p))
local_alias "Lcl" => extension_l M zf e V e Γ
local_alias "Dst" => extension_l M zf B R B Ω
open Forest RandomInput
local_alias "E" => extension_l M zf
variable (hw₀ : M.IsOmega w) (hb : M.mem b B)

/-- A local name for a map of the Cantor space of the marker stage. -/
def LocalChart (e V w t : M.Domain) (ord : Cond_order_d M e V e) : Prop :=
  Name_d M e t ∧ ∀ Γ, ∀ γ : Generic_d M e V e Γ, ∀ p, Γ p →
    ∀ j : M.Domain → (E e V e Γ).Domain, (∀ x s, Check_d M p x s → Qval_d M e V e Γ s (j x)) →
    ∀ L, Qval_d M e V e Γ t L →
    ∃ Q, (E e V e Γ).IsPowerSetOf Q (j w) ∧
      (E e V e Γ).IsSetFunctionFromTo (pairing (preserves_zfc_l ord Z γ)) L Q Q ∧
      Uniform_d (E e V e Γ) (j w) L ∧ Separates_d (E e V e Γ) (j w) L

def Continues (B R b e w t f : M.Domain) (ord : Cond_order_d M B R B) : Prop :=
  ∀ Ω, ∀ gen : Generic_d M B R B Ω, Ω b → (∃ p, M.mem p e ∧ Ω p) →
    ∀ u : M.Domain → (E B R B Ω).Domain, (∀ x s, Check_d M b x s → Qval_d M B R B Ω s (u x)) →
    ∀ L F, Qval_d M B R B Ω t L → Qval_d M B R B Ω f F →
      ExtendedGraph_d (pairing (preserves_zfc_l ord Z gen)) F L (u w)

include Z sys he rel hw₀ hb in
theoremₛ continue_sampler (localMap : LocalChart Z e V w t (sys.restricted_order Z he rel)) :
    ∃ f, SamplerName Z B R b e f w sys.order ∧ Continues Z B R b e w t f sys.order := by
  obtainₛ I,fi,id := ⟪p ∈ e ↦ q ∈ e | q = p⟫ using pairs
  have reg := sys.restricted_map Z he rel id
  have nt := nmap_name_l M zf (fun a c ac => (reg.domain a c ac).2.2.1)
    (nmap_identity_l zf id localMap.1)
  obtain_dep ⟨f,nf,spec⟩ := extension_name Z sys.order hb nt w
  have cont : Continues Z B R b e w t f sys.order := by
    rintro Ω gen gb ⟨p,hp,gp⟩ u chk L F vl vf
    apply spec Ω gen u chk L F vl vf
    obtain_dep ⟨g,j,_,checks,all,one,_⟩ :=
      sys.restriction Z gen he rel hp gp gb u chk
    have ord := sys.restricted_order Z he rel
    have nz := preserves_zfc_l ord Z g
    have ext := preserves_zfc_l sys.order Z gen
    have nat := image_omega_kp_l j one all zf (ZF.modelsKP (ZFC.models_zf_l nz)) hw₀
    obtain_dep ⟨Y,ty⟩ := name_value_l (R := V) (z := e) (U := fun p => M.mem p e ∧ Ω p) localMap.1
    obtain_dep ⟨Q,powQ,ff,uni,sep⟩ := localMap.2 _ g p ⟨hp,gp⟩ j checks Y ty
    obtain_dep ⟨m',inj',full',ground',values⟩ := sys.compare_fibre Z he rel g gen
      (fun x hx => ⟨fun h => ⟨hx,h⟩,And.right⟩) ⟨hp,gp⟩ gb j checks u chk
    have same := qval_unique_l vl (values _ _ localMap.1 ty)
    obtain_dep ⟨P',py'⟩ := ZF.exists_powerSet (ZFC.models_zf_l ext) (m' (j w))
    obtain_dep ⟨A,fa,cl,ua,sa,_⟩ := persistent_chart nz ext m' inj' full' nat powQ py' ff uni sep
    rw [same,←ground' w]
    exact ⟨A,⟨P',py',fa,cl⟩,ua,sa⟩
  refine ⟨f,⟨nf,?_⟩,cont⟩
  intro Ω gen gb hit u check F vf
  obtain_dep ⟨L,vl⟩ := name_value_l (R := R) (z := B) (U := Ω) nt
  obtain_dep ⟨⟨P',powP,ff,_⟩,uni,sep⟩ := cont Ω gen gb hit u check L F vl vf
  exact ⟨⟨P',powP,ff⟩,uni,sep⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
