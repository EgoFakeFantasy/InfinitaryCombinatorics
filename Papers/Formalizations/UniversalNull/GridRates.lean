import Formalizations.UniversalNull.GridSectionRead
import Formalizations.UniversalNull.StateSquare
import Formalizations.UniversalNull.RatePullback
import Formalizations.UniversalNull.GridFibreMap

/-! Base change preserves each specified state on all old conditions. Both quotient completions are computed in their respective extensions. -/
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
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)
variable (ou : Cond_order_d M U T U) (right : Projection_d pairs U T D V g)
    (sec : Section_d pairs U T D V g L) (hc : M.mem c U) (high : ∀ u, M.mem u U → ent u c T)
variable (grid : Grid_d M C S U T f g X R)
    (ph : Projection_d pairs X R U T h)
    (co : ∀ x u, ent x u h ↔ M.mem x X ∧ ∃ p, KPair_d M x p u)

include hw od oc pr hb top ou right sec hc high grid ph co in
theoremₛ grid_rates (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (col : LeftColumn_d M C f L I) (fi : fn I C X) :
    StateSquare_d M w D V b C S f U T c X R h L I := by
  apply square_by_choice Z enum onto ou ph hc high sec.1
  intro t v nt tv Ξ gg e chk inj full X' src K vk
  have gs := project_generic Z od right gg
  obtain_dep ⟨p,gp⟩ := gg.inhabited
  have gc := gg.upward _ _ gp hc (high _ (gg.proper _ gp).1)
  have ez := preserves_zfc_l ou Z gg
  have jz := preserves_zfc_l od Z gs
  obtain_dep ⟨j,cj,ji,all,m,mi,mf,same,vals⟩ :=
    section_extension Z od ou right hb top gg sec gc e chk
  obtain_dep ⟨H,vh⟩ := name_value_l (R := V) (z := D) (U := projected M D V g Ξ) nt.1
  obtain_dep ⟨Y,old,S₀,resY,oy,rate⟩ := name_at Z od gs hb top nt j cj ji all vh
  obtain_dep ⟨r,nr⟩ := gname_exists_l zf hc
  obtain_dep ⟨Γ,vg⟩ := name_value_l (R := T) (z := U) (U := Ξ) nr.1
  have trace := gname_value_l zf ou gg nr vg e chk
  obtain_dep ⟨B',R',Y',F',read,resX,ox,dst,cuts,dense⟩ :=
    grid_fibre_map Z ez e inj full od oc ou pr right grid co gg trace
  have eqX : B' = X' := ez.1.eq_of_same_members _ _ fun y => (read y).trans (src y).symm
  subst B'
  have eqY : m Y = Y' := by
    apply image_fibre ez m mf j e (fun x => M.mem x C ∧ Accepted M f (projected M D V g Ξ) x) same
    · exact fun y => (old y).trans (exists_congr fun _ => and_assoc.symm)
    exact fun y => (dst y).trans (exists_congr fun _ => and_assoc.symm)
  subst Y'
  have res := transfer_restriction jz ez m mi mf resY
  rw [same S] at res
  have sec' := grid_section_read Z ez e inj full od pr co gg trace cuts sec col fi
  have nat := image_omega_kp_l j ji all zf (ZF.modelsKP (ZFC.models_zf_l jz)) hw
  obtain_dep ⟨N,price,ok⟩ := rating_pullback jz nat ez m mi mf oy rate ox (dense _ res) sec'
  rw [same w] at price
  rw [qval_unique_l vk (vals _ _ _ vh tv)]
  exact ⟨N,⟨R',resX,ox,price⟩,ok⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
