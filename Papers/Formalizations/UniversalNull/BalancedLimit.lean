import Formalizations.UniversalNull.SliceAgreement
import Formalizations.UniversalNull.MeshReflection
import Formalizations.UniversalNull.TraceGeneric
import Formalizations.UniversalNull.CheckTrials

/-! Agreement holds for every maximal extension of the filter of
conditional trials. The estimated digits may lie on cell boundaries. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
open Average Forest
namespace Disintegration
open Pricing
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

variable (ord : Cond_order_d M D V D) (reg : Regular_d M D V B S z)
    (alg : BooleanZF.Cba_d pairs B S z) (big : BooleanZF.Cba_d pairs A R o)
    (emb : BooleanZF.Cbh_d pairs B S z A R o L)
    (mono : ∀ Y Y' y, ent Y y L → ent Y' y L → Y = Y')
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (e : M.Domain → N₁.Domain)
    (inj : Function.Injective e) (full : ∀ q v, N₁.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
    {Γ H' Q' : N₁.Domain} (trace : ∀ v, N₁.mem v Γ ↔ ∃ p, Ω p ∧ e p = v)
    (cut : TraceBase_d N₁ (e B) (e L) Γ H')
local_alias "target" => kpair_interpretation_l N₁ (And.left Z') (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l e inj full (KP.exists_pair kp) Z'.1
local_alias "mem" => image_member_l e inj full
open YesMetaZFC.SetTheory.Internal
variable (hw : M.IsOmega w) (pan : Panel_d pairs A R o J F)
    (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (positive : Samples.Positive_d pairs w A o H F)
    (exhaust : Exhaust_d pairs w B S z L H F)
variable {T' K' O' s' : N₁.Domain}
    (filt : Trials_d target (e w) (e J) T' K')
    (rule : ∀ Y, N₁.mem Y K' ↔ N₁.MemberSubset Y T' ∧ Conditioned_d N₁ (e F) (e R) H' (e H) T' Y)
    (maxO : FilterZF.Maximal_d (ℳ := N₁) T' O') (sub : N₁.MemberSubset K' O')

include ord reg inj full gen trace cut hw tr filt rule maxO sub in
theoremₛ agree (inh : ∃ a, N₁.mem a H') (bal : Balanced_d pairs w B z L H F x r)
    (hs : UnitReal_d target (e w) s') (lim : Limit_d target (e w) O' (e F) (e x) s') :
    ValueEq_d N₁ (e r) s' := by
  have nat := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l Z')) hw
  have hr := transfer_real Z Z' e inj full hw nat bal.1
  apply from_near hr hs (move Z Z' e inj full hw nat (1+1+1))
  intro p
  obtain_dep ⟨n,rfl⟩ := move_onto Z Z' e inj full hw nat p
  let k := digit bal.1 n
  have nk : ent n.val k.val r := digit_entry bal.1 n
  have ek := moved_digit Z Z' e inj full hw nat n k hr ((edge _ _ _).mp nk)
  obtain_dep ⟨l,el⟩ := move_onto Z Z' e inj full hw nat (digit hs (move Z Z' e inj full hw nat n))
  have nl : Entry_d N₁ (e n.val) (e l.val) s' := by
    have h := digit_entry hs (move Z Z' e inj full hw nat n)
    rw [← el] at h
    exact h
  rw [ek,← el]
  apply move_near
  obtain_dep ⟨v,vh,seen⟩ := conditioned_cell Z' inh rule maxO sub lim nl
  obtain_dep ⟨Y,y,yb,yy,hit,rfl⟩ := (trace_read Z Z' e inj full trace cut _).mp vh
  have nz := ((generic_completion Z ord reg gen).proper Y ⟨yb,hit⟩).2
  obtain_dep ⟨W,wh,fit⟩ := bal.2 Y yb nz y yy n.val n.mem k.val nk
  obtain_dep ⟨d,dw,u,ut,sl,X',sx,cell⟩ := seen _ ((mem).mpr wh)
  obtain_dep ⟨D,hd,rfl⟩ := (full W _).mp dw
  obtain_dep ⟨T,st⟩ := slice_exists Z F y D
  have eq := slice_unique Z' sl (check_slice Z Z' e inj full st)
  subst u
  obtain_dep ⟨X,hx⟩ := slice_exists Z F x T
  have eq' := slice_unique Z' sx (check_slice Z Z' e inj full hx)
  subst X'
  obtain_dep ⟨_,ft',i,it⟩ := filt.1 _ ut
  obtain_dep ⟨j,jt,_⟩ := (full T _).mp it
  have ft := slice_fin Z (tr.1 _ (tr.2.1.1 W wh D hd)).2.1 st
  have band := reflect_band Z Z' e inj full hw nat n l ft ft' (slice_sub hx)
    (within Z' nat ((mem).mpr n.mem) cell)
  have agree := fit D hd T st ⟨j,jt⟩ X hx _ l.mem band
  exact ⟨(three_iff Z k l).mp agree.1,(three_iff Z l k).mp agree.2⟩

end Disintegration
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
