import Formalizations.UniversalNull.FactorImage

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

include full small pool view in
theoremₛ choose_pool :
    ∃ J, N₁.IsSetFunctionFromTo target J (e W) W' ∧
      ∀ s r, Entry_d N₁ s r J → PoolRow_d N₁ r s H' A' P' S' := by
  refine pool_representative Z' small pool ?_ view.2.1
  intro t ht
  obtain_dep ⟨s,hs,rfl⟩ := (full _ _).mp ht
  exact view.1 _ hs

include oc names small next step' view gg fj rep in
theoremₛ pool_images :
    Generic_d M C S C orig ∧
    ∃ m : (oldU).Domain → (newU).Domain,
      (∀ x y, (oldU).mem x y ↔ (newU).mem (m x) (m y)) ∧ Function.Injective m ∧ Function.Surjective m ∧
      (∀ x a, Gval_d M C S C orig x a ↔ Gval_d N₁ P' S' P' Ξ (e x) (m a)) ∧
      ∀ a d, oldV A a → oldV T d → newV A' (m a) ∧ newV T' (m d) ∧
        ∀ s x v, oldV s x → (oldU).mem x a → Entry_d N₁ (e s) v J' → newV v (m x) := by
  obtain_dep ⟨g,j,jr,ji,jo,base,vals⟩ := view.2.2.2 _ gg
  refine ⟨g,j,jr,ji,jo,base,?_⟩
  intro a d va vd
  obtain ⟨va',vd'⟩ := same_factor_over Z Z' e oc names small next gg g j jr jo va vd
  refine ⟨va',vd',?_⟩
  intro s x v vx hx sv
  obtain_dep ⟨u,su,eq⟩ := rep _ _ sv
  have vu := vals _ _ _ vx su
  obtain_dep ⟨p,gp,mem⟩ := (qval_mem_forcing_l small zf₁ gg vu va').mpr ((jr _ _).mp hx)
  have nv := (eq _ mem)
  obtain_dep ⟨y,vy⟩ := name_value_l (R := S') (z := P') (U := Ξ)
    (show Name_d N₁ P' v from ⟨W',fj.output_mem_of_pairMember sv,step'.closed⟩)
  have same := (qval_eq_l small zf₁ gg vy vu).mp ⟨p,gp,nv⟩
  exact same ▸ vy

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
