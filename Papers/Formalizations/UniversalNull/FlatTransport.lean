import Formalizations.UniversalNull.FactorFilter
import Formalizations.UniversalNull.CompletionPoints
import YesMetaZFC.Model.Forcing.TwoStep.Flatten.Value

/-! Evaluate a single flattened name in both generics and in the positive completion, keeping every ground parameter fixed. -/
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
open Forest Insertion BooleanZF
variable {Φ Ψ Λ : M.Domain} {Ω : M.Domain → Prop}
    (od : Cond_order_d M B R B) (gen : Generic_d M B R B Ω)
    (gb : Ω b)
    (step : Two_step_d M B R B b A T W C S) (oc : Cond_order_d M C S C)
local_alias "firstM" => extension_l M zf B R B Ω
variable (ι : M.Domain → (firstM).Domain)
    (chk : ∀ x s, Check_d M b x s → Qval_d M B R B Ω s (ι x))
    {Q' L' P' : (firstM).Domain}
    (va : Qval_d M B R B Ω A Q') (vt : Qval_d M B R B Ω T L')
    (ord : Cond_order_d firstM Q' L' Q')
    {Ξ : (firstM).Domain → Prop} (gg : Generic_d firstM Q' L' Q' Ξ)
local_alias "twoM" => extension_l firstM (preserves_zf_l od zf gen) Q' L' Q' Ξ
local_alias "both" => Compose_generic_d M B R B C Ω Ξ
local_alias "jointM" => extension_l M zf C S C both

include gb step oc chk va vt ord gg in
theoremₛ double_values :
    ∃ m : (twoM).Domain → (jointM).Domain,
      (∀ a d, (twoM).mem a d ↔ (jointM).mem (m a) (m d)) ∧
      Function.Injective m ∧ Function.Surjective m ∧
      (∀ x a, Gval_d firstM Q' L' Q' Ξ (ι x) a ↔ Gval_d M C S C both x (m a)) ∧
      ∀ s u v r, Flat_d M B R B C s u → Qval_d M B R B Ω s v →
        Qval_d firstM Q' L' Q' Ξ v r → Qval_d M C S C both u (m r) := by
  have g := (two_step_compose_l od zf gen step oc gb va vt gg).1
  have eq : ∀ p q, (firstM).mem p Q' → (firstM).mem q Q' →
      (Entry_d firstM p q L' ↔ Entry_d firstM p q L') := fun _ _ _ _ => Iff.rfl
  obtain_dep ⟨j,values,mem,ji,jo⟩ := two_step_iso_l od zf gen step oc va vt eq ord gg gb
  have over := curry_ground_l od zf gen step ord gg g j values ji gb ι chk
  obtain_dep ⟨m,right⟩ := Classical.axiomOfChoice jo
  have left a : m (j a) = a := ji (right _)
  refine ⟨m,fun a d => ((mem _ _).trans (by rw [right,right])).symm,
    fun _ _ h => (right _).symm.trans ((congrArg j h).trans (right _)),
    fun a => ⟨j a,left a⟩,fun x a => ((over x (m a)).trans (by rw [right])).symm,?_⟩
  intro s u v r flat sv vr
  obtain_dep ⟨a,ua⟩ := name_value_l (R := S) (z := C) (U := both) (flat_name_l M zf flat)
  have cv := flat_value_l od zf gen step oc gb va vt eq ord gg flat sv vr
  have same := curry_value_unique_l zf (values _ _ ua) cv
  rwa [← same,left]

variable (comp : OpenPart_d pairs C S D V z I J h) (dense : Dmap_d C S C I J I h)
    {σ₀ : M.Domain → Prop} (gc : Generic_d M C S C σ₀)
    {α₀ : M.Domain → Prop} (ga : Generic_d M I J I α₀)
    (view : ∀ x, α₀ x ↔ M.mem x D ∧ ∃ p, σ₀ p ∧ M.mem p x)

include oc comp dense gc ga view in
theoremₛ completion_values :
    ∃ m : (extension_l M zf C S C σ₀).Domain → (extension_l M zf I J I α₀).Domain,
      (∀ a s t, Qval_d M C S C σ₀ s a → Nmap_d M h s t → Qval_d M I J I α₀ t (m a)) ∧
      (∀ a d, (extension_l M zf C S C σ₀).mem a d ↔ (extension_l M zf I J I α₀).mem (m a) (m d)) ∧
      Function.Injective m ∧ Function.Surjective m ∧
      ∀ x a, Gval_d M C S C σ₀ x a ↔ Gval_d M I J I α₀ x (m a) := by
  obtain_dep ⟨ro,ba,part,fh,pr⟩ := comp
  have pull : Pull_generic_d M h α₀ = σ₀ := by
    funext p
    apply propext
    constructor
    · rintro ⟨x,px,gx⟩
      have hp := fh.input_mem_of_pairMember px
      exact (ropen_condition_hit_l zf oc hp (proper Z hp) (pr _ _ px).2.1
        (pr _ _ px).2.2 gc).mp ((view _).mp gx).2
    intro gp
    obtain_dep ⟨x,hx,px⟩ := fh.2.2 _ (gc.proper _ gp).1
    exact ⟨x,px,(view _).mpr ⟨((part.1 _).mp hx).1,p,gp,(pr _ _ px).2.1⟩⟩
  subst σ₀
  obtain_dep ⟨a,ha⟩ := ga.inhabited
  have oi := part_order Z ba (fun _ h => h) part
  exact (dense.regular_l oi).dense_ground_values_l zf oc oi dense.functional ga ha
    (fun _ b => dense.dense _ b.1 b.2.1)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
