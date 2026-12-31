import Formalizations.UniversalNull.CheckedHom
import Formalizations.UniversalNull.CheckedExtension
import Formalizations.UniversalNull.VaryingOccurrence
import Formalizations.UniversalNull.CoreMap

/-! Evaluate an old two-step event after enlarging the ground model. The new section is the closed-core image of the actual old section over the restricted generic. -/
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

include Z Z' inj full step ce ce' jv in
theoremₛ checked_commutes (x : M.Domain) : j (e x) = e' (ι x) := by
  obtain_dep ⟨u,cu,_,_⟩ := zf_check_l M zf step.base x
  exact qval_unique_l (jv _ _ (ce _ _ cu)) (ce' _ _ (image_check_l ι inj full kp Z'.1 cu))

include Z Z' inj full hw py ord gg step reg names ck bn ev ng fu codes py' names' step' big' reg'
  ck' varied ff map ee ef ce ei' ef' ce' ji jf jv va vt vp va' vt' vp' gb vl vr vg in
theoremₛ compare_sections {Y' : N₁.Domain} (xy : Entry_d N₁ (ι X) Y' h')
    (oldY : ∀ s, (Old).mem s Y₀' ↔ hitOld X s)
    (newY : ∀ s, (New).mem s Y₁' ↔ hitNew Y' s) :
    CoreImage oz nz j (e w) P₀ A₀' L₀' P₁ A₁' Y₀' Y₁' := by
  have oldNat := (checked_law Z oz e ee ef hw py).1
  have oldPow := (Prefix.read_full_random Z ord gs e hw py names ee ef step.base gb va vt vp).2.1.1
  have hn := image_omega_kp_l ι inj full zf (ZF.modelsKP (ZFC.models_zf_l Z')) hw
  have rnd := Prefix.read_full_random Z' ordN gg e' hn py' names' ei' ef' step'.base gb va' vt' vp'
  have nat := (checked_law Z' nz e' ei' ef' hn py').1
  have book := read_book Z ord gs vp vl bn (ce w k ck)
  have xd := (im).mp (ff.input_mem_of_pairMember xy)
  obtain_dep ⟨u,_,xu⟩ := fu.2.2 _ xd
  obtain_dep ⟨U₀,vu⟩ := name_value_l (R := R) (z := B) (U := fun p => Ξ (ι p)) (codes _ _ xu).1
  obtain_dep ⟨meas,y,read,rep⟩ := read_representative Z ord step reg gs va e ee ef ce vp ck
    ev vr ng vg vu xd (codes _ _ xu)
  have y0 : y = Y₀' := (oz).1.eq_of_same_members _ _ fun s => (read s).trans (oldY s).symm
  subst y
  have ew := checked_commutes Z Z' ι inj full step e ce e' ce' j jv w
  obtain_dep ⟨U₁,core⟩ := cores nz (j (e w)) P₁ (j L₀') (j U₀)
  have oldPy : (Old).IsPowerSetOf P₀ (e w) := by
    exact oldPow
  have meas' := core_meas oz nz j ji jf oldNat oldPy (ew.symm ▸ nat) (ew.symm ▸ rnd.2.1.1)
    book core meas
  refine ⟨U₀,U₁,meas,rep,core,?_⟩
  rw [ew] at core meas' ⊢
  obtain_dep ⟨y,_,ry⟩ := event_of_meas nz nat rnd meas'
  have cut := varying_section Z' ordN step' big' reg' gg va' vt' gb e' ce' vp' ck' ff map rnd nat
    (jv _ _ vl) (image_function_l ι inj full fu) (jv _ _ vu) core meas' ry varied ((edge _ _ _).mp xu) xy
  have eq : y = Y₁' := (nz).1.eq_of_same_members _ _ fun s => (cut s).trans (newY s).symm
  exact eq ▸ ry

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
