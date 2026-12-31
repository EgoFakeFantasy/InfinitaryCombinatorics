import Formalizations.UniversalNull.CheckedMarks
import Formalizations.UniversalNull.ComparePrices
import Formalizations.UniversalNull.ActualTable
import Formalizations.UniversalNull.CheckedPayoff

/-! The checked table has actual generic realizations on the recomputed base. Its voter columns may therefore be formed on the same panel as the new ones. -/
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
variable {P' A' T' t' W' C' S' D' V' k' z' h' O' : N₁.Domain}
    (py' : N₁.IsPowerSetOf P' (ι w))
    (names' : FactorNames_d N₁ (ι B) (ι R) A' T' t')
    (step' : Two_step_d N₁ (ι B) (ι R) (ι B) (ι b) A' T' W' C' S')
    (big' : Cond_order_d N₁ C' S' C') (reg' : Forest.Regular_d N₁ C' S' D' V' z')
    (alg' : BooleanZF.Cba_d target D' V' z')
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
variable {u' Q' F' K' Y' : N₁.Domain}
    (oldAct : ActualName_d M w B R b W t A T D F z V K E u)
    (newAct : ActualName_d N₁ (ι w) (ι B) (ι R) (ι b) W' t' A' T' D' F' z' V' K' Q' u')

include Z Z' inj full hw py ord gg step reg names ee ef ce ei' ef' ce' ji jf jv va vt vp gb oldAct in
theoremₛ checked_actual_view {v₀ : (Old).Domain} (vu : qv u v₀) (graph : Birth.Graph_d zf B R b u Y X) :
    (∃ Γ, (∀ x, (New).mem x Γ ↔ ∃ p, Ξ p ∧ e' p = x) ∧
      PayLaw_d (ip nz) (e' (ι w)) (e' (ι D)) (e' (ι V)) (e' (ι z)) (e' (ι z)) Γ (j v₀)) ∧
    ReadsAt nz e' (ι w) (ι D) (ι X) Ξ (j v₀) := by
  obtain_dep ⟨Γ,trace,law⟩ := (read_actual_view Z ord step reg gs va vt e ee ef ce vp oldAct vu).1
  have comm := checked_commutes Z Z' ι inj full step e ce e' ce' j jv
  have nat := (checked_law Z oz e ee ef hw py).1
  have em : ∀ a, ¬ (New).mem a (e' (ι z)) := by
    intro a ha
    obtain ⟨x,hx,_⟩ := (ef' _ _).mp ha
    obtain ⟨y,hy,_⟩ := (full _ _).mp hx
    exact reg.2.1 _ hy
  constructor
  · have pay := checked_pay_law oz nat nz j ji jf law em (j Γ)
    rw [comm w,comm D,comm V,comm z] at pay
    refine ⟨j Γ,?_,pay⟩
    intro x
    rw [jf]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨p,gp,rfl⟩ := (trace _).mp hy
      exact ⟨ι p,gp,(comm p).symm⟩
    rintro ⟨p,gp,rfl⟩
    obtain ⟨q,_,rfl⟩ := (full _ _).mp (gg.proper _ gp).1
    exact ⟨e q,(trace _).mpr ⟨q,gp,rfl⟩,comm q⟩
  intro x hx r pay n hn k hk W mark
  obtain ⟨x₀,hx₀,rfl⟩ := (full _ _).mp hx
  obtain ⟨n₀,hn₀,rfl⟩ := (full _ _).mp hn
  obtain ⟨k₀,hk₀,rfl⟩ := (full _ _).mp hk
  obtain ⟨W₀,wm,rfl⟩ := (checked_mark Z Z' ι inj full).mp mark
  obtain ⟨r₀,pr⟩ := law.1 _ ((image_member_l e ee ef).mpr hx₀)
  have pr' := checked_payoff oz nat nz j ji jf pr
  rw [comm w,comm x₀] at pr'
  have eq := unique_payoff nz pay pr'
  subst r
  have rd := graph_reads_at Z ord gs e ee ef ce gb graph vu (w := w) (D := D)
  rw [← comm n₀,← comm k₀,← image_entry_iff_l j ji jf (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l oz))) (nz).1,
    ← rd _ hx₀ _ pr _ hn₀ _ hk₀ _ wm]
  constructor
  · rintro ⟨p,gp,hp⟩
    obtain ⟨q,hq,rfl⟩ := (full _ _).mp hp
    exact ⟨q,gp,hq⟩
  exact fun ⟨p,gp,hp⟩ => ⟨ι p,gp,(im).mpr hp⟩

include Z Z' inj full hw py ord step reg top names in
theoremₛ checked_realizations (table : ActualTable_d zf w B R b W t A T D F z V K E X) :
    Realizations Z' (ι B) (ι R) (ι w) (ι D) (ι V) (ι z) (ι z) (ι X) := by
  obtain_dep ⟨u,_,Y,act,_,_,graph,_⟩ := table
  intro Ξ gg
  obtain_dep ⟨p,gp⟩ := (gs).inhabited
  have gb : Ξ (ι b) := (gs).upward _ _ gp step.base (top _ ((gs).proper _ gp).1)
  obtain_dep ⟨e,ce,ef,ee⟩ := check_map_l ord zf gs gb
  obtain_dep ⟨e',ce',ef',ei'⟩ := check_map_l ordN (ZFC.models_zf_l Z') gg gb
  obtain_dep ⟨j,ji,jf,jv⟩ := checked_extension Z Z' ι inj full ord gg
  obtain_dep ⟨A₀',va⟩ := name_value_l (R := R) (z := B) (U := fun p => Ξ (ι p)) names.1
  obtain_dep ⟨T₀',vt⟩ := name_value_l (R := R) (z := B) (U := fun p => Ξ (ι p)) names.2.1
  obtain_dep ⟨P₀,vp⟩ := name_value_l (R := R) (z := B) (U := fun p => Ξ (ι p)) names.2.2.1
  obtain_dep ⟨v₀,vu⟩ := name_value_l (R := R) (z := B) (U := fun p => Ξ (ι p)) act.1
  obtain_dep ⟨⟨Γ,trace,law⟩,read⟩ := checked_actual_view Z hw py Z' ι inj full ord gg step reg names e ee ef ce
    e' ei' ef' ce' j ji jf jv va vt vp gb act vu graph
  exact ⟨preserves_zfc_l ordN Z' gg,e',Γ,j v₀,ei',ef',trace,law,read⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
