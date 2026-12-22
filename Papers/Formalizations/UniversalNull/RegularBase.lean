import Formalizations.UniversalNull.FaDenseUpper
import Formalizations.UniversalNull.GridRates
import Formalizations.UniversalNull.DenseForward

/-! A regular function on the lower side transports names and checked points. A commuting upper map detects exactly the conditions in the generic quotient. -/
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
open Forest Insertion Samples Samples.Pricing
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    (ou : Cond_order_d M U T U) (hc : M.mem c U) (high : ∀ p, M.mem p U → ent p c T)
    (oa : Cond_order_d M A R A) (pg : Projection_d pairs A R U T g)
    (map : Dmap_d C S C A R A h) (fh : fn h C A)
    (fl : fn L D U) (reg : Reg_map_d M D V D U T U L) (bc : ent b c L)
    (edge : ∀ p x i j, ent p x h → ent p i f → ent x j g → ent i j L)
    {Ξ : M.Domain → Prop} (gg : Generic_d M U T U Ξ)
local_alias "fromU" => Pull_generic_d M L Ξ
local_alias "atD" => extension_l M zf D V D (Pull_generic_d M L Ξ)
local_alias "atU" => extension_l M zf U T U Ξ

include od ou hb fl reg bc gg in
theoremₛ with_regular_base (gc : Ξ c) (e : M.Domain → (atU).Domain)
    (ce : ∀ x t, Check_d M c x t → Qval_d M U T U Ξ t (e x)) :
    Generic_d M D V D fromU ∧
    ∃ j : M.Domain → (atD).Domain,
      (∀ x t, Check_d M b x t → Qval_d M D V D fromU t (j x)) ∧
      Function.Injective j ∧ (∀ x v, (atD).mem v (j x) ↔ ∃ y, M.mem y x ∧ j y = v) ∧
      ∃ m : (atD).Domain → (atU).Domain, Function.Injective m ∧
        (∀ x v, (atU).mem v (m x) ↔ ∃ y, (atD).mem y x ∧ m y = v) ∧
        (∀ x, m (j x) = e x) ∧
        ∀ a s t, Qval_d M D V D fromU s a → Nmap_d M L s t → Qval_d M U T U Ξ t (m a) := by
  have hit : Pull_generic_d M L Ξ b := ⟨c,bc,gc⟩
  have gen := reg_generic_l od ou zf reg gg ⟨b,hit⟩
  obtain_dep ⟨j,cj,all,ji⟩ := check_map_l od zf gen hit
  obtain_dep ⟨m,vals,full,mi⟩ := stage_extension_l od ou zf reg gg ⟨b,hit⟩
  refine ⟨gen,j,cj,ji,all,m,mi,full,?_,vals⟩
  intro x
  obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf hb x
  obtain_dep ⟨t,ct,_⟩ := zf_check_l M zf (gg.proper _ gc).1 x
  have one y : ent b y L ↔ y = c := ⟨fun by' => fl.1.2 _ _ _ by' bc,fun h => h.symm ▸ bc⟩
  exact qval_unique_l (vals _ _ _ (cj _ _ cs) (nmap_check_l zf one cs ct)) (ce _ _ ct)

include pr pg fh fl edge in
theoremₛ dense_accepted (Ξ : M.Domain → Prop) (p : M.Domain) :
    M.mem p C ∧ Accepted M f (Pull_generic_d M L Ξ) p ↔
      ∃ x, ent p x h ∧ Accepted M g Ξ x := by
  constructor
  · rintro ⟨hp,i,pi,j,ij,gj⟩
    obtain_dep ⟨x,hx,px⟩ := fh.2.2 _ hp
    obtain_dep ⟨k,_,xk⟩ := pg.1.2.2 _ hx
    obtain rfl := fl.1.2 _ _ _ ij (edge _ _ _ _ px pi xk)
    exact ⟨x,px,j,xk,gj⟩
  rintro ⟨x,px,j,xj,gj⟩
  have hp := fh.input_mem_of_pairMember px
  obtain_dep ⟨i,_,pi⟩ := pr.1.2.2 _ hp
  exact ⟨hp,i,pi,j,edge _ _ _ _ px pi xj,gj⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
