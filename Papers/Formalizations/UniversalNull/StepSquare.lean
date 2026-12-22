import Formalizations.UniversalNull.StepDense

/-! The old two-step quotient maps densely into the iteration of the old quotient with the full random forcing in the intermediate model. -/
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
variable (src : ∀ x, N₁.mem x P' → ∃ p, M.mem p C ∧ e p = x)
    (op : ∀ p q, N₁.mem (e p) P' → N₁.mem (e q) P' → (nen (e p) (e q) S' ↔ ent p q S))
    (dst : ∀ x, N₁.mem x Q' ↔ ∃ y p s,
      M.mem y X ∧ KPair_d M y p s ∧ N₁.mem (e p) P' ∧ e y = x)
    (oq : ∀ x y, N₁.mem (e x) Q' → N₁.mem (e y) Q' → (nen (e x) (e y) R' ↔ ent x y V))
variable {I' : N₁.Domain}
    (fi : N₁.IsSetFunctionFromTo target I' Q' X') (law : StepImage M N₁ e X P' J' I')
    {x' y' v' : N₁.Domain}

include full oc names step big small next pool step' high view enum onto src op dst oq in
theoremₛ step_square (top : ∀ r, M.mem r C → ent r b S)
    (large : Cond_order_d N₁ X' V' X') :
    ∃ J I, N₁.IsSetFunctionFromTo target J (e W) W' ∧
      (∀ s r, nen s r J → PoolRow_d N₁ r s H' A' P' S') ∧
      N₁.IsSetFunctionFromTo target I Q' X' ∧ StepImage M N₁ e X P' J I ∧
      Dmap_d Q' R' Q' X' V' X' I := by
  obtain_dep ⟨J,fj,rep⟩ := choose_pool Z Z' e full small pool view
  obtain_dep ⟨I,fi,law⟩ :=
    step_image Z Z' e full oc names step small next step' high view fj rep enum onto dst
  refine ⟨J,I,fj,rep,fi,law,⟨?_,?_,fi.1.2,?_,?_,?_⟩⟩
  · exact fun _ h _ => (fi.2.2 _ h).imp fun _ a => a.2
  · intro p x px
    have hp := fi.input_mem_of_pairMember px
    have hx := fi.output_mem_of_pairMember px
    exact ⟨⟨hp,proper Z' hp⟩,hx,proper Z' hx⟩
  · intro a' b' x' y' ax by' ab
    obtain_dep ⟨a,p,s,s',ha,ps,hp,ss,px,rfl⟩ := (law _ _).mp ax
    obtain_dep ⟨b,q,t,t',hb,qt,hq,tt,qy,rfl⟩ := (law _ _).mp by'
    have le := (oq _ _ (fi.input_mem_of_pairMember ax) (fi.input_mem_of_pairMember by')).mp ab
    obtain ⟨pq,st⟩ := (two_step_le_l step ha hb ps qt).mp le
    obtain ⟨sw,_,ms⟩ := (two_step_mem_l step ps).mp ha
    obtain ⟨tw,_,mt⟩ := (two_step_mem_l step qt).mp hb
    have down := (op _ _ hp hq).mpr pq.2.2
    exact (two_step_le_l step' (fi.output_mem_of_pairMember ax) (fi.output_mem_of_pairMember by')
      px qy).mpr ⟨⟨hp,proper Z' hp,down⟩,pool_order Z Z' e oc names step small next step' view
        fj rep enum onto hp hq down sw ms ss tw mt tt st⟩
  · exact fun _ _ _ _ => step_reflect Z Z' e oc names step big small next step' view fj rep enum onto
      dst oq fi law
  exact fun _ hx _ => step_dense Z Z' e full oc names step big small next step' view fj rep enum onto
    src op fi law top large hx

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
