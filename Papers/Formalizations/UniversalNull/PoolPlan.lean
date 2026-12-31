import Formalizations.UniversalNull.MatchedSlots
import Formalizations.UniversalNull.SharedRandomRule
import Formalizations.UniversalNull.StepColumns
import Formalizations.UniversalNull.PointsAfter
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
open Samples Samples.Pricing
variable {U' G' B' R₀' z' a' : N₁.Domain}
    (rand : RandomInput.Full_d target (e w) Z'₀ N' O')
    (ro : Regular_d N₁ N' O' B' R₀' z') (alg : BooleanZF.Cba_d target B' R₀' z')
    (pos : ∀ i, N₁.mem i a' ↔ N₁.mem i B' ∧ i ≠ z')
    (low : PointMap_d target U' G' a' R₀' N' k')

include hw py inj full oc names step big small view onto src op dst oq old co oq' rand ro alg pos low in
theoremₛ pool_plan_over (top : ∀ x, M.mem x C → ent x b S) (ck : Check_d M b w k)
    (hb : N₁.mem (e b) P') (great : ∀ x, N₁.mem x P' → nen x (e b) S')
    (le : ∀ x y, nen x y R' → nen x y (e V))
    (marks : MarksBelow e w P C S b A t k X Λ Z'₀ N' O' k') :
    ∃ H D₀ V₀ n B₀ O₀ a p i h Φ, LocalPlan_d target (e w) U' G' Q' R' P' S' (e L)
      H D₀ V₀ n B₀ O₀ a p i h Φ ∧ Marked_d N₁ (e V) H (e Λ) := by
  have nat := (checked_law Z Z' e inj full hw py).1
  have power := rand.2.1.1
  obtain_dep ⟨M₀,V₀,z,fam,empty,ord,base⟩ := ropen_completion_l zf₁ small
  have eq := Z'.1.eq_of_same_members z z' fun x =>
    ⟨fun h => (empty _ h).elim,fun h => (ro.2.1 _ h).elim⟩
  subst z
  have sm : Regular_d N₁ P' S' M₀ V₀ z' := ⟨fam,empty,ord⟩
  obtain_dep ⟨A₁,T₁,t₁,W₁,X₁,V₁,c₁,f₁,D₁,R₁,F₁,U₁,k₁,Λ₁,Φ₁,stage⟩ :=
    random_stage Z' nat power small hb great sm base enum onto
  obtain_dep ⟨L₁,sec,_,read⟩ := stage_section Z' stage
  have st := stage
  obtain_dep ⟨_,_,_,_,_,names₁,pool₁,step₁,large,_,hc,roof,_,_,cn₁,reg,ba,_,_,_,ff,_,_⟩ := stage
  obtain_dep ⟨J₁,I₁,fj₁,rep₁,fi₁,law₁,dm₁⟩ := step_square Z Z' e full oc names step big small
    names₁ pool₁ step₁ great view enum onto src op dst oq top large
  obtain_dep ⟨b₁,_,hi⟩ := positive_part Z' D₁ R₁ z'
  obtain_dep ⟨h₁,up,points⟩ := points_after Z' large hc roof reg ba hi.1 dm₁
  have cols := pool_columns Z Z' e inj full src op dst oq fi₁ law₁ old co sec cn₁ oq' large dm₁
    ff read points
  have match' := pool_marks Z hw py Z' e inj full oc names step small names₁ step₁ great view
    fj₁ rep₁ dst fi₁ law₁ top ck rfl power points (fun _ h => (up.1.2.2 _ h).imp fun _ g => g.2) marks
  obtain_dep ⟨H,p,plan,mark⟩ := random_plan_over Z' nat power st rand ro alg pos hi.1 low up enum onto
    cols match' le
  exact ⟨H,_,_,_,_,_,_,p,_,_,_,plan,mark⟩

/- Specialization retaining the priced interface. -/
include hw py inj full oc names step big small view onto src op dst oq old co oq' rand ro alg pos low in
theoremₛ pool_plan (top : ∀ x, M.mem x C → ent x b S) (ck : Check_d M b w k)
    (hb : N₁.mem (e b) P') (great : ∀ x, N₁.mem x P' → nen x (e b) S')
    (price : OrderPrice_d target (e w) P' S')
    (le : ∀ x y, nen x y R' → nen x y (e V))
    (marks : MarksBelow e w P C S b A t k X Λ Z'₀ N' O' k') :
    ∃ H D₀ V₀ n B₀ O₀ a p i h Φ, LocalPlan_d target (e w) U' G' Q' R' P' S' (e L)
      H D₀ V₀ n B₀ O₀ a p i h Φ ∧ Marked_d N₁ (e V) H (e Λ) := by
  exact pool_plan_over Z hw py Z' e inj full oc names step big small view enum onto src op dst oq old co oq' rand ro alg pos low top ck hb great le marks

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
