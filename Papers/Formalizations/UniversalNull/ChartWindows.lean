import Formalizations.UniversalNull.GraphWindow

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
variable {Ω : M.Domain → Prop}
variable (prep : Prepared pairs w a B R D S) (gen : Generic_d M B R B Ω)
local_alias "target" => extension_l M (ZFC.models_zf_l Z) B R B Ω
local_alias "loc" => extension_l M (ZFC.models_zf_l Z) e V e (fun p => M.mem p e ∧ Ω p)
variable (gb : Ω b) (ι : M.Domain → (target).Domain)
variable (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
variable (full : ∀ x y, (target).mem y (ι x) ↔ ∃ i, M.mem i x ∧ ι i = y)
variable (inj : Function.Injective ι)
local_alias "ez" => preserves_zfc_l prep.sys.order Z gen
open Forest RandomInput
variable (he : M.mem e D) (rel : ∀ x y, ent x y J ↔ M.mem x e ∧ M.mem y e ∧ ent x y R)
    (chart : LocalChart Z e J w h (prep.sys.restricted_order Z he rel))
    (cont : Continues Z B R b e w h f prep.sys.order)

include prep gen gb chk he rel chart cont in
theoremₛ chart_windows (hit : ∃ p, M.mem p e ∧ Ω p)
    {F' y' : (target).Domain} (vf : Qval_d M B R B Ω f F') (hy : (target).MemberSubset y' (ι w)) :
    ∃ x', Entry_d (target) y' x' F' ∧ (target).MemberSubset x' (ι w) ∧
      ∀ n, M.mem n w → ∃ m, M.mem m w ∧
        ∀ x, Agree_d (target) (ι m) (ι x) y' →
          ∃ b₀ z v, M.mem b₀ e ∧ M.mem z e ∧ Ω z ∧ BitWindow_d M e J b₀ h m x n v z ∧
            ((target).mem (ι n) x' ↔ M.mem n v) := by
  obtain_dep ⟨p,hp,gp⟩ := hit
  obtain_dep ⟨g,j,_,check,all,one,_⟩ := prep.sys.restriction Z gen he rel hp gp gb ι chk
  obtain_dep ⟨σ,inj',full',same,values⟩ := prep.sys.compare_fibre Z he rel g gen
    (fun x hx => ⟨fun h => ⟨hx,h⟩,And.right⟩) ⟨hp,gp⟩ gb j check ι chk
  obtain_dep ⟨L,vl⟩ := name_value_l (R := J) (z := e) (U := fun t => M.mem t e ∧ Ω t) chart.1
  obtain_dep ⟨_,_,_,uni,_⟩ := chart.2 _ g _ ⟨hp,gp⟩ j check L vl
  obtain_dep ⟨⟨Q,powQ,ff,ext⟩,_⟩ := cont Ω gen gb ⟨p,hp,gp⟩ ι chk _ _ (values _ _ chart.1 vl) vf
  obtain_dep ⟨x',hx,entry⟩ := ff.2.2 y' ((powQ y').mpr hy)
  have cl := ((ext _ _).mp entry).2.2
  rw [←same w] at cl
  refine ⟨x',entry,(powQ x').mp hx,?_⟩
  intro n hn
  obtain_dep ⟨m,hm,cert⟩ := graph_window Z (prep.sys.restricted_order Z he rel)
    g ⟨hp,gp⟩ j check all one vl uni ez σ inj' full' cl prep.omega hn
  refine ⟨m,hm,?_⟩
  intro x ag
  rw [←same m,←same x] at ag
  obtain_dep ⟨z,v,gz,pin,bit⟩ := cert x ag
  rw [same n] at bit
  exact ⟨p,z,v,hp,gz.1,gz.2,pin,bit⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
