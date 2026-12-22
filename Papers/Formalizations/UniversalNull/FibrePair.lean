import Formalizations.UniversalNull.FibreCondition
import Formalizations.UniversalNull.FactorPoint
import YesMetaZFC.Model.Forcing.TwoStep.Generic.Composition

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
open RandomInput Forest
variable {Γ : M.Domain → Prop}
variable (sys : Fibres M B R B D S) (hd : M.mem d D)
    (rel : ∀ x y, ent x y V ↔ M.mem x d ∧ M.mem y d ∧ ent x y R)
local_alias "Mid" => extension_l M zf d V d Γ
open Prefix
variable (ord : Cond_order_d M d V d) (gmid : Generic_d M d V d Γ) (gp : Γ p)
    (names : FactorNames_d M d V A F t) (step : Two_step_d M d V d p A F U C K)
    (dst : Cond_order_d M C K C)
    (bk : Book_d M w P T) (sr : M.SuccessorOf r j) (flags : Flags pairs w T j W Γ)
    (hi : M.mem i j) (jr : M.mem j r) (hr : M.mem r w) (hk : M.mem k w)
local_alias "zm" => preserves_zfc_l ord Z gmid
local_alias "second" => Second_generic_d M zf d V d Γ

include hw py ord gmid gp names step dst bk sr flags hi jr hr hk in
theoremₛ fibre_pair (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    ∃ Ψ, Generic_d M C K C Ψ ∧ First_generic_d M d V Ψ = Γ ∧
      ∃ (ι : M.Domain → (Mid).Domain) (D' V' c : (Mid).Domain),
        (∀ x t, Check_d M p x t → Qval_d M d V d Γ t (ι x)) ∧
        Qval_d M d V d Γ A D' ∧ Qval_d M d V d Γ F V' ∧ second Ψ D' V' c ∧
        ∀ {N : Structure.{u}} (zn : N.Models ZFC)
          (m : (Mid).Domain → N.Domain), Function.Injective m →
          (∀ x y, N.mem y (m x) ↔ ∃ a, (Mid).mem a x ∧ m a = y) →
          ∀ P', N.IsPowerSetOf P' (m (ι w)) → ∀ y, InTree_d N (m (ι w)) (m c) y →
          ∃ x, N.mem x P' ∧ Unary_d (pairing zn) (m (ι w)) (m (ι k)) x y ∧
            ∀ b, M.mem b T → Flag M W Γ b → ¬InTree_d N (m (ι w)) (m (ι b)) x := by
  obtain_dep ⟨ι,chk,all,inj⟩ := check_map_l ord zf gmid gp
  obtain_dep ⟨D',va⟩ := name_value_l (R := V) (z := d) (U := Γ) names.1
  obtain_dep ⟨V',vf⟩ := name_value_l (R := V) (z := d) (U := Γ) names.2.1
  obtain_dep ⟨Q',vt⟩ := name_value_l (R := V) (z := d) (U := Γ) names.2.2.1
  obtain_dep ⟨ω,hω,random,_⟩ := read_random Z ord names gmid step.base gp va vf vt
  have nat := image_omega_kp_l ι inj all zf (ZF.modelsKP (ZFC.models_zf_l zm)) hw
  have eq := (zm).1.eq_of_same_members ω (ι w) (fun x => ⟨hω.2 _ nat.1 x,nat.2 _ hω.1 x⟩)
  subst ω
  obtain_dep ⟨c,hc,pick⟩ := fibre_condition Z hw py ord gmid gp ι chk all inj bk sr flags
    random.2.1.1 random hi jr hr hk
  obtain_dep ⟨lst,full⟩ := extension_countable_l zf (B := d) (R := V) (z := d) (G := Γ) enum onto
  obtain_dep ⟨Δ,gen,hit⟩ := internal_generic_l random.2.2.1 lst full hc (Insertion.proper zm hc)
  obtain ⟨g,first,recover⟩ := two_step_compose_l ord zf gmid step dst gp va vf gen
  exact ⟨_,g,funext fun x => propext (first x),ι,D',V',c,chk,va,vf,(recover _).mp hit,pick⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
