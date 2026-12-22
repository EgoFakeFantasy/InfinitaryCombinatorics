import Formalizations.UniversalNull.ReopenComparison
import Formalizations.UniversalNull.RandomStage

/-! Recompute the random stage and all its section maps in the larger model before choosing the weak old state. -/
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
open Forest Insertion YesMetaZFC.SetTheory.InnerModel
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι) (full : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "target" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj full (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj full
variable (ord : Cond_order_d M B R B)
    {Ξ : N₁.Domain → Prop} (gg : Generic_d N₁ (ι B) (ι R) (ι B) Ξ)
local_alias "Old" => extension_l M zf B R B (fun p => Ξ (ι p))
local_alias "New" => extension_l N₁ (ZFC.models_zf_l Z') (ι B) (ι R) (ι B) Ξ
local_alias "qv" => Qval_d M B R B (fun p => Ξ (ι p))
local_alias "qv'" => Qval_d N₁ (ι B) (ι R) (ι B) Ξ
open Samples Samples.Pricing Samples.Disintegration Birth Samples.Average Samples.Mesh RandomInput
variable (step : Two_step_d M B R B b A T W C S) (big : Cond_order_d M C S C)
    (reg : Forest.Regular_d M C S D V z) (alg : BooleanZF.Cba_d pairs D V z)
    (top : ∀ p, M.mem p B → ent p b R) (names : FactorNames_d M B R A T t)
    (ck : Check_d M b w k) (bn : BookName_d M B R k t l)
    (ev : PoolEval_d M B b W r) (ng : Gname_d (M := M) B b G) (fu : fn U D Q)
    (codes : ∀ Y u, ent Y u U → RepresentativeName_d M u Y B R b k t A G r)
variable {P' A' T' t' W' C' S' D' V' k' h' O' : N₁.Domain}
    (py' : N₁.IsPowerSetOf P' (ι w))
    (names' : FactorNames_d N₁ (ι B) (ι R) A' T' t')
    (step' : Two_step_d N₁ (ι B) (ι R) (ι B) (ι b) A' T' W' C' S')
    (big' : Cond_order_d N₁ C' S' C') (reg' : Forest.Regular_d N₁ C' S' D' V' (ι z))
    (alg' : BooleanZF.Cba_d target D' V' (ι z))
    (ck' : Check_d N₁ (ι b) (ι w) k')
    (varied : Varying_d N₁ (ι D) (ι U) (ι B) (ι R) k' t' (ι l) C' O')
    (ff : N₁.IsSetFunctionFromTo target h' (ι D) D')
    (map : ∀ a Y, Entry_d N₁ a Y h' ↔ N₁.mem a (ι D) ∧ EventClosure_d N₁ C' S' O' a Y)
local_alias "ordN" => image_cond_order_l kp Z'.1 ι inj full ord
local_alias "gs" => old_generic Z Z' ι inj full gg
local_alias "oz" => preserves_zfc_l ord Z gs
local_alias "nz" => preserves_zfc_l ordN Z' gg
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "hitOld" => Prefix.InFiber M Z B R (fun p => Ξ (ι p))
local_alias "hitNew" => Prefix.InFiber N₁ Z' (ι B) (ι R) Ξ
variable (e : M.Domain → (Old).Domain) (ee : Function.Injective e)
    (ef : ∀ a y, (Old).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ce : ∀ a v, Check_d M b a v → qv v (e a))
    (e' : N₁.Domain → (New).Domain) (ei' : Function.Injective e')
    (ef' : ∀ a y, (New).mem y (e' a) ↔ ∃ x, N₁.mem x a ∧ e' x = y)
    (ce' : ∀ a v, Check_d N₁ (ι b) a v → qv' v (e' a))
    (j : (Old).Domain → (New).Domain) (ji : Function.Injective j)
    (jf : ∀ a y, (New).mem y (j a) ↔ ∃ x, (Old).mem x a ∧ j x = y)
    (jv : ∀ s a, qv s a → qv' (ι s) (j a))
variable {P₀ A₀' T₀' L₀' E₀' Γ X₀' Y₀' H₀' K₀' z₀' g₀' : (Old).Domain}
    {P₁ A₁' T₁' X₁' Y₁' H₁' K₁' z₁' g₁' : (New).Domain}
    (va : qv A A₀') (vt : qv T T₀') (vp : qv t P₀)
    (va' : qv' A' A₁') (vt' : qv' T' T₁') (vp' : qv' t' P₁)
    (gb : Ξ (ι b)) (vl : qv l L₀') (vr : qv r E₀') (vg : qv G Γ)
variable (nr : Name_d M B r)
    (seq : Nat → N₁.Domain) (onto : Function.Surjective seq)
variable (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
    {K' H' F' E' f' X' Y' : N₁.Domain}
    (pr' : Projection_d target C' S' (ι B) (ι R) f')
    (coord' : ∀ x p, Entry_d N₁ x p f' ↔ N₁.mem x C' ∧ ∃ s, KPair_d N₁ x p s)
    (base' : Forest.Regular_d N₁ (ι B) (ι R) K' H' (ι z)) (emb' : Embedding_d target C' f' K' H' (ι z) D' V' F' E')
variable {Λ k₀ l₀ G₀ h₀ : M.Domain} {Λ' k₁ l₁ G₁ h₁ N' R' I' J' a' : N₁.Domain}
    (book : ClosedBook_d M w P Λ)
    (rand : Full_d pairs w P N O) (old : Forest.Regular_d M N O I J z)
    (ck₀ : Check_d M b w k₀) (cl₀ : Check_d M b Λ l₀)
    (tab : CoreTable_d pairs w P N I B R b k₀ t l₀ C G₀)
    (ff₀ : fn h₀ I D)
    (map₀ : ∀ a Y, ent a Y h₀ ↔ M.mem a I ∧ EventClosure_d M C S G₀ a Y)
    (book' : ClosedBook_d N₁ (ι w) P' Λ')
    (rand' : Full_d target (ι w) P' N' R') (old' : Forest.Regular_d N₁ N' R' I' J' (ι z))
    (ck₁ : Check_d N₁ (ι b) (ι w) k₁) (cl₁ : Check_d N₁ (ι b) Λ' l₁)
    (tab' : CoreTable_d target (ι w) P' N' I' (ι B) (ι R) (ι b) k₁ t' l₁ C' G₁)
    (ff' : N₁.IsSetFunctionFromTo target h₁ I' D')
    (map' : ∀ a Y, Entry_d N₁ a Y h₁ ↔ N₁.mem a I' ∧ EventClosure_d N₁ C' S' G₁ a Y)
variable {Q₀ : M.Domain} {Q' ρ' g' : N₁.Domain}
    (ba : BooleanZF.Cba_d pairs K H z) (ba' : BooleanZF.Cba_d target K' H' (ι z))
    (ground' : BooleanZF.Cba_d target I' J' (ι z))
    (table : ActualTable_d zf w B R b W t A T D F z V K Q₀ X)
    (table' : ActualTable_d (ZFC.models_zf_l Z') (ι w) (ι B) (ι R) (ι b) W' t' A' T' D' F' (ι z) V' K' Q' X')
    (inc : N₁.IsSetFunctionFromTo target ρ' (ι I) I')
    (read : ∀ a, M.mem a I → ∀ x', Entry_d N₁ (ι a) x' ρ' → CoreImage Z Z' ι w P N Λ P' N' a x')
variable (ground : BooleanZF.Cba_d pairs I J z) (data : CellPrice_d pairs w P N I J z g)
    (enum : Nat → M.Domain) (surj : Function.Surjective enum)

include Z Z' inj full hw py ord step big reg alg top names py' onto pr coord base emb book rand old
  ck₀ cl₀ tab ff₀ map₀ rand' old' ba ground' table ground data surj in
theoremₛ reopen_construction :
    ∃ g' ρ', CellPrice_d target (ι w) P' N' I' J' (ι z) g' ∧
      BooleanZF.Bh_d target (ι I) (ι J) (ι z) I' J' (ι z) ρ' ∧
      (∀ a b v, Entry_d N₁ a v ρ' → Entry_d N₁ b v ρ' → a = b) ∧
      (∀ a, M.mem a I → ∀ x', Entry_d N₁ (ι a) x' ρ' ↔ CoreImage Z Z' ι w P N Λ P' N' a x') ∧
      (∀ x y r s, Entry_d N₁ x y ρ' → Entry_d N₁ x r (ι g) → Entry_d N₁ y s g' → ValueEq_d N₁ r s) ∧
      ∀ σ, Charge_d target (ι w) (ι K) (ι H) (ι z) σ →
        ∃ f u, ReopenedInput_d target (ι w) (ι K) (ι H) (ι z) σ (ι X) N' R' P' I' J'
          (ι D) (ι V) (ι F) (ι h₀) ρ' g' f u := by
  have nat := image_omega_kp_l ι inj full zf (ZF.modelsKP (ZFC.models_zf_l Z')) hw
  have top' : ∀ p, N₁.mem p (ι B) → Entry_d N₁ p (ι b) (ι R) := by
    intro p hp
    obtain ⟨p,hp₀,rfl⟩ := (full _ _).mp hp
    exact (edge _ _ _).mp (top _ hp₀)
  obtain_dep ⟨K',H',o',fam,em,order,ba'⟩ := ropen_completion_l (ZFC.models_zf_l Z') ordN
  have same : o' = ι z := Z'.1.eq_of_same_members _ _ fun x =>
    ⟨fun h => (em _ h).elim,fun h => (old'.2.1 _ h).elim⟩
  subst o'
  have base' : Forest.Regular_d N₁ (ι B) (ι R) K' H' (ι z) := ⟨fam,old'.2.1,order⟩
  obtain_dep ⟨A',T',t',W',C',S',_,f',D',V',F',E',_,_,_,_,_,_,_,_,names',_,step',big',_,_,_,_,
    pr',coord',reg',alg',emb',_⟩ := random_stage Z' nat py' ordN ((im).mpr step.base) top' base' ba' seq onto
  obtain_dep ⟨Λ',k₁,l₁,G₁,h₁,g',book',ck₁,cl₁,tab',ff',map',data',_,_,_,Q',X',_,table',condition⟩ :=
    random_conditioning Z' seq onto (ι w) P' N' R' I' J' (ι z) (ι B) (ι R) (ι b) K' H' A' T' t' W'
      C' S' D' V' f' F' E' nat py' rand' old' ground' ordN top' base' ba' names' step' big' reg'
      alg' pr' coord' emb'
  obtain_dep ⟨ρ',hom,mono,cores,margin⟩ := core_bridge Z Z' ι inj full hw py nat py' rand old ground
    data rand' old' ground' data' book
  have inc := hom.function
  have read := fun a ha x' => (cores a ha x').mp
  refine ⟨g',ρ',data',hom,mono,cores,margin,?_⟩
  obtain_dep ⟨k,ck,nk,_⟩ := zf_check_l M zf step.base w
  obtain_dep ⟨l,bn⟩ := book_name Z ord enum surj nk names.2.2.1
  obtain_dep ⟨r,ev,nr⟩ := pool_eval Z step
  obtain_dep ⟨G,ng⟩ := gname_exists_l zf step.base
  obtain_dep ⟨Q,U,fu,codes⟩ := representative_names Z ord step big reg hw py names ck top ev enum surj ng nr
  obtain_dep ⟨O',varied⟩ := varying_occurrence Z' (ι D) (ι U) (ι B) (ι R) k₁ t' (ι l) C'
  obtain_dep ⟨h',ff,map⟩ := occurrence_map Z' big' reg' (ι D) O'
  exact reopen_comparison Z hw py Z' ι inj full ord step big reg alg top names ck bn ev ng fu codes py'
    names' step' big' reg' alg' ck₁ varied ff map nr seq onto pr coord base emb pr' coord' base' emb' book rand old ck₀ cl₀ tab ff₀ map₀
    book' rand' old' ck₁ cl₁ tab' ff' map' ba ba' ground' table table' inc read condition

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
