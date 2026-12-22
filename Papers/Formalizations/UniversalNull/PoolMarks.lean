import Formalizations.UniversalNull.StepColumns
import Formalizations.UniversalNull.PoolExpansion
import Formalizations.UniversalNull.RandomPlan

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
variable {I' L' f' : N₁.Domain}
    (fi : N₁.IsSetFunctionFromTo target I' Q' X') (law : StepImage M N₁ e X P' J' I')
    (old : Section_d pairs X V C S f L)
    (co : ∀ x p, ent x p f ↔ M.mem x X ∧ ∃ s, KPair_d M x p s)
    (new : Section_d target X' V' P' S' f' L')
    (cn : ∀ x p, nen x p f' ↔ N₁.mem x X' ∧ ∃ s, KPair_d N₁ x p s)
    (oq' : Cond_order_d N₁ Q' R' Q') (large : Cond_order_d N₁ X' V' X')
    (dm : Dmap_d Q' R' Q' X' V' X' I')
variable {Λ : M.Domain} {Z'₀ N' O' k' h' : N₁.Domain}

def MarksBelow (w P C S b A t k X Λ : M.Domain) (Z₀ N O K : N₁.Domain) : Prop :=
  ∀ u v, nen u v (e Λ) → ∃ E x Y i,
    Clopen_d M w P E ∧ Slot_d M C S b A t k E X x ∧ e x = v ∧
      RandomInput.Expand_d N₁ (e w) Z₀ (e E) Y ∧ nen u i K ∧ Rpr_d N O N Y i

include hw py inj full oc names step small next step' high view fj rep dst fi law in
theoremₛ pool_marks (top : ∀ x, M.mem x C → ent x b S)
    (ck : Check_d M b w k) (eq : e b = b') (power : N₁.IsPowerSetOf Z'₀ (e w))
    (points : ∀ u v i, nen u v I' → (nen u i h' ↔ Rpr_d X' V' X' v i))
    (fh : ∀ v, N₁.mem v Q' → ∃ y, nen v y h')
    (marks : MarksBelow e w P C S b A t k X Λ Z'₀ N' O' k') :
    ∀ u v, nen u v (e Λ) → ∃ E i x r y, Clopen_d N₁ (e w) Z'₀ E ∧ nen u i k' ∧
      Rpr_d N' O' N' E i ∧ N₁.mem x X' ∧ KPair_d N₁ x b' r ∧
      Spans Z' b' (e w) E t' r (D := P') (V := S') ∧ nen v y h' ∧ Rpr_d X' V' X' x y := by
  intro u v uv
  obtain_dep ⟨E,x,Y,i,ce,slot,rfl,ex,ui,yi⟩ := marks _ _ uv
  have trace := checked_law Z Z' e inj full hw py
  have dense := (trace.2 _ power).1
  have ce' := check_clopen e inj full ce
  have cy := (expand_clopen Z' trace.1 dense ce' ex).1
  obtain_dep ⟨_,s,_,xs,_⟩ := slot.2
  have hb : N₁.mem (e b) P' := eq.symm ▸ step'.base
  have live := (dst _).mpr ⟨x,b,s,slot.1,xs,hb,rfl⟩
  obtain_dep ⟨z,hz,xz⟩ := fi.2.2 _ live
  obtain_dep ⟨a,p,r,s',_,ar,_,rs,ps,ax⟩ := (law _ _).mp xz
  have same := inj ax
  subst a
  obtain ⟨h₁,h₂⟩ := kpair_injective_l M xs ar
  subst p r
  obtain_dep ⟨y,xy⟩ := fh _ live
  have sp := spans_of_slot Z oc top names ck slot xs step.base
  refine ⟨Y,i,z,s',y,cy,ui,yi,hz,eq ▸ ps,?_,xy,(points _ _ _ xz).mp xy⟩
  exact pool_expansion Z Z' e oc names step small next step' high view fj rep top slot.1 xs rs sp
    (fun _ h => dense.1 _ (ce'.1 _ h)) ex

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
