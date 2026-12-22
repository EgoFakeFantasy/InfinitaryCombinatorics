import Formalizations.UniversalNull.PoolOrder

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

def StepImage (M N₁ : Structure.{u}) (e : M.Domain → N₁.Domain)
    (X : M.Domain) (P₀ J₀ I₀ : N₁.Domain) : Prop :=
  ∀ x y, Entry_d N₁ x y I₀ ↔ ∃ a p s t,
    M.mem a X ∧ KPair_d M a p s ∧ N₁.mem (e p) P₀ ∧ Entry_d N₁ (e s) t J₀ ∧
      KPair_d N₁ y (e p) t ∧ e a = x

include oc names step small next step' high view fj rep enum onto in
theoremₛ step_image_mem {y : N₁.Domain} (hx : M.mem x X) (key : KPair_d M x p s)
    (hp : N₁.mem (e p) P') (st : nen (e s) s' J') (out : KPair_d N₁ y (e p) s') :
    N₁.mem y X' := by
  obtain ⟨sw,_,mem⟩ := (two_step_mem_l step key).mp hx
  exact (two_step_mem_l step' out).mpr ⟨fj.output_mem_of_pairMember st,⟨hp,proper Z' hp,high _ hp⟩,
    pool_member Z Z' e oc names step small next step' view fj rep enum onto hp sw mem st⟩

include full oc names step small next step' high view fj rep enum onto dst in
theoremₛ step_image :
    ∃ I, N₁.IsSetFunctionFromTo target I Q' X' ∧ StepImage M N₁ e X P' J' I := by
  obtainₛ I,fi,law := ⟪x ∈ Q' ↦ y ∈ X' | ∃ p s t,
    kpair_sat_l(x,p,s) ∧ entry_sat_l(s,t,J') ∧ kpair_sat_l(y,p,t)⟫ using target
  case total =>
    intro x hx
    obtain_dep ⟨a,p,s,ha,key,_,rfl⟩ := (dst _).mp hx
    obtain_dep ⟨t,_,st⟩ := fj.2.2 _ ((full _ _).mpr ⟨s,((two_step_mem_l step key).mp ha).1,rfl⟩)
    obtain_dep ⟨y,yt⟩ := (target).total (e p) t
    exact ⟨y,e p,e s,t,image_kpair_l e full key,st,yt⟩
  case unique =>
    rintro x _ y z ⟨p,s,t,ps,st,yt⟩ ⟨q,u,v,qu,uv,zv⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l N₁ ps qu
    obtain rfl := fj.1.2 _ _ _ st uv
    exact (target).unique yt zv
  case bound =>
    rintro x y hx ⟨p,s,t,key,st,yt⟩
    obtain_dep ⟨a,i,j,ha,ij,hi,rfl⟩ := (dst _).mp hx
    obtain ⟨rfl,rfl⟩ := kpair_injective_l N₁ key (image_kpair_l e full ij)
    exact step_image_mem Z Z' e oc names step small next step' high view fj rep enum onto ha ij hi st yt
  refine ⟨I,fi,fun x y => (law _ _).trans ⟨?_,?_⟩⟩
  · rintro ⟨hx,p,s,t,key,st,yt⟩
    obtain_dep ⟨a,i,j,ha,ij,hi,rfl⟩ := (dst _).mp hx
    obtain ⟨rfl,rfl⟩ := kpair_injective_l N₁ key (image_kpair_l e full ij)
    exact ⟨a,i,j,t,ha,ij,hi,st,yt,rfl⟩
  rintro ⟨a,p,s,t,ha,key,hp,st,yt,rfl⟩
  exact ⟨(dst _).mpr ⟨a,p,s,ha,key,hp,rfl⟩,e p,e s,t,image_kpair_l e full key,st,yt⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
