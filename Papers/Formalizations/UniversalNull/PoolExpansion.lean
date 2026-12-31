import Formalizations.UniversalNull.ExpansionTwice
import Formalizations.UniversalNull.PoolImages
import Formalizations.UniversalNull.FullSlot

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
open Forest Insertion
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (e : M.Domain → N₁.Domain)
    (inj : Function.Injective e) (full : ∀ q v, N₁.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    {P' Q' S' R' : N₁.Domain}
local_alias "target" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l e inj full (KP.exists_pair kp) Z'.1
open RandomInput
variable {A' T' t' W' b' C' V' J' H' X' Y' : N₁.Domain}
    (oc : Cond_order_d M C S C) (names : FactorNames_d M C S A T t)
    (step : Two_step_d M C S C b A T W X V) (big : Cond_order_d M X V X)
    (small : Cond_order_d N₁ P' S' P') (next : FactorNames_d N₁ P' S' A' T' t')
    (pool : Name_pool_d N₁ P' A' t' W') (step' : Two_step_d N₁ P' S' P' b' A' T' W' X' V')
    (high : ∀ x, N₁.mem x P' → Entry_d N₁ x b' S')
    (view : PoolView Z Z' e C S W P' S' H')
    {Ξ : N₁.Domain → Prop} (gg : Generic_d N₁ P' S' P' Ξ)
local_alias "zf₁" => ZFC.models_zf_l Z'
local_alias "orig" => fun p => Ξ (e p)
local_alias "oldU" => extension_l M zf C S C orig
local_alias "newU" => extension_l N₁ zf₁ P' S' P' Ξ
local_alias "oldV" => Qval_d M C S C orig
local_alias "newV" => Qval_d N₁ P' S' P' Ξ
variable (gc : Generic_d M C S C orig)
    (m : (oldU).Domain → (newU).Domain)
    (rel : ∀ x y, (oldU).mem x y ↔ (newU).mem (m x) (m y))
    (mi : Function.Injective m) (mo : Function.Surjective m)
variable (fj : N₁.IsSetFunctionFromTo target J' (e W) W')
    (rep : ∀ s r, Entry_d N₁ s r J' → PoolRow_d N₁ r s H' A' P' S')
variable (enum : Nat → N₁.Domain) (onto : Function.Surjective enum)
    {s' u' p' q' : N₁.Domain}
local_alias "nen" => Entry_d N₁
local_alias "pmem" => Mem_force_d M C S C

include oc names step small next step' high view fj rep in
theoremₛ pool_expansion (top : ∀ x, M.mem x C → ent x b S)
    (hx : M.mem x X) (xs : KPair_d M x b s) (ss : nen (e s) s' J')
    (sp : Spans Z b w K t s (D := C) (V := S))
    (sub : N₁.MemberSubset (e K) Q') (ex : RandomInput.Expand_d N₁ (e w) Q' (e K) Y') :
    Spans Z' b' (e w) Y' t' s' (D := P') (V := S') := by
  intro Ξ gg j cj ji ja P₂ Y₂ vp₂ vy₂
  obtain_dep ⟨gc,m,rel,_,mo,base,vals⟩ := pool_images Z Z' e oc names small next step' view gg fj rep
  obtain_dep ⟨p,gp⟩ := gc.inhabited
  have gb := gc.upward _ _ gp step.base (top _ (gc.proper _ gp).1)
  have gb' := gg.upward _ _ gp step'.base (high _ (gg.proper _ gp).1)
  obtain_dep ⟨i,ci,fa,ii⟩ := check_map_l oc zf gc gb
  have same (a : M.Domain) : m (i a) = j (e a) :=
    ((gval_check_map_l small zf₁ gg gb' j cj _ _).mp
      ((base _ _).mp ((gval_check_map_l oc zf gc gb i ci _ _).mpr rfl))).symm
  obtain_dep ⟨a,va⟩ := name_value_l (R := S) (z := C) (U := orig) names.1
  obtain_dep ⟨d,vd⟩ := name_value_l (R := S) (z := C) (U := orig) names.2.1
  obtain_dep ⟨P₁,vp⟩ := name_value_l (R := S) (z := C) (U := orig) names.2.2.1
  obtain_dep ⟨Y₁,vy⟩ := name_value_l (R := S) (z := C) (U := orig)
    (show Name_d M C s from ⟨W,((two_step_mem_l step xs).mp hx).1,step.closed⟩)
  have ya := (two_step_fiber_l oc zf gc step gb va Y₁).mpr ⟨x,b,s,hx,gb,xs,vy⟩
  obtain ⟨va',vd',read⟩ := vals a d va vd
  have eqY := qval_unique_l (read _ _ _ vy ya ss) vy₂
  have fac := read_random Z oc names gc step.base gb va vd vp
  have fac' := read_random Z' small next gg step'.base gb' va' vd' vp₂
  have ez := preserves_zfc_l small Z' gg
  have eqP := (factor_unique ez (factor_image (preserves_zfc_l oc Z gc) ez m mo rel fac) fac').2.2
  have out := expansion_image m mo rel (sp _ gc i ci ii fa _ _ vp vy)
  rw [same,same,eqY,eqP] at out
  exact expansion_twice j ji ja sub ex out

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
