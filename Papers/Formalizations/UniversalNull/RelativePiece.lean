import Formalizations.UniversalNull.ForestStage
import Formalizations.UniversalNull.BirthTable
import Formalizations.UniversalNull.DenseRead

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
open Forest RandomInput Insertion
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
variable (ord : Cond_order_d M e J e) (names : FactorNames_d M e J A T t)
    (step : Two_step_d M e J e d A T N C K) (dst : Cond_order_d M C K C)
    (ro : Regular_d M C K D V z)
    (eval : Evaluates_d M w P e J d A C D L Λ) (hk : M.mem k w)
variable (mark : MarkRelation_d M v O b k P s B W e J μ)
variable (reads : StageReads M w P s R v O b B W e J) (os : Cond_order_d M s R s)
    (table : BirthTable_d pairs w P s R v O b B W e J d A L C H)
open Guardrail.Prediction

variable {Δ : M.Domain → Prop} (gen : Generic_d M e J e Δ)

include hw py ord mark os gen in
theoremₛ front_cylinder (hk : M.mem k w) (hn : M.mem n w) (sn : M.SuccessorOf n k)
    (hm : M.mem m w)
    (front : ∀ x, M.mem x P → ∃ a, M.mem a s ∧ M.mem a E ∧
      ∀ y, M.mem y P → Agree_d M m x y → Seen M μ y a Δ)
    (sum : M.IsOrdinalAddition pairs l n m) (ka : Agree_d M n k a) (cyl : Tube_d M P l a U) :
    ∃ p t, Δ p ∧ M.mem t s ∧ M.mem t E ∧ CarriesLabel_d pairs w P s R v O b B W e J p U t := by
  obtain_dep ⟨x,hx,xa⟩ := Prefix.strip Z hw py ka
  obtain_dep ⟨t,ht,te,seen⟩ := front _ hx
  have sub : M.MemberSubset n l := fun i hi =>
    ZF.ordinalAddition_left_member_mem_value zf pairs ((hw.isOrdinal kp).mem hn)
      ((hw.isOrdinal kp).mem hm) hi sum
  obtain_dep ⟨p,gp,lab⟩ := uniform_label Z ord mark gen hk ht (os.refl _ ht) (U := U) (by
    intro y hy
    have ay := ((cyl _).mp hy).2
    obtain_dep ⟨a',ha',a'y⟩ := Prefix.strip Z hw py (link ka (trim sub ay))
    exact ⟨a',ha',⟨n,hn,sn,a'y⟩,seen _ ha' ((Prefix.agreement Z hw hn hm sum xa a'y).mpr ay)⟩)
    hw py
  exact ⟨p,t,gp,ht,te,lab⟩

variable {N₀ : Structure.{u}} (zn : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι) (all : ∀ x y, N₀.mem y (ι x) ↔ ∃ p, M.mem p x ∧ ι p = y)

include hw py ord reads os gen zn inj all in
theoremₛ relative_piece (ed : DenseLabels_d M s R E)
    {P' A' J' r' : N₀.Domain} (fact : Factor_d (pairing zn) J' A' P')
    (hr : N₀.mem r' A') :
    ∃ p U t, Δ p ∧ M.mem t s ∧ M.mem t E ∧ Clopen_d M w P U ∧
      CarriesLabel_d pairs w P s R v O b B W e J p U t ∧
      ∃ u, Entry_d N₀ u r' J' ∧ InsideTree_d N₀ A' (ι w) (ι U) u := by
  have law := checked_law Z zn ι inj all hw py
  obtain_dep ⟨w',hw',random,_⟩ := fact
  have eq := zn.1.eq_of_same_members w' (ι w)
    (fun x => ⟨hw'.2 _ law.1.1 x,law.1.2 _ hw'.1 x⟩)
  subst w'
  obtain_dep ⟨k',n',r,hk',hn',succ,hv,vr,key⟩ := refine_key zn law.1 random hr
  obtain_dep ⟨k,hk,rfl⟩ := (all w k').mp hk'
  obtain_dep ⟨n,hn,rfl⟩ := (all w n').mp hn'
  have sn := (image_successor_iff_l kp zn.1 ι inj all).mpr succ
  obtain_dep ⟨μ,mark⟩ := mark_relation Z v O b k P s B W e J
  obtain_dep ⟨m,hm,front⟩ := ((reads _ hk _ mark).2 _ gen).1 _ ed
  have wo := hw.isOrdinal kp
  obtain_dep ⟨l,sum,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n (wo.mem hm)
  have hl := ZF.ordinalAddition_mem_omega zf pairs hw hn hm sum
  have sub : M.MemberSubset n l := fun i hi =>
    ZF.ordinalAddition_left_member_mem_value zf pairs (wo.mem hn) (wo.mem hm) hi sum
  obtain_dep ⟨a,U,_,ka,cyl,u,uv,inside⟩ := old_tube Z zn ι inj all hw py random hv hl sub key
  obtain_dep ⟨p,t,gp,ht,te,lab⟩ := front_cylinder Z hw py ord mark os gen hk hn sn hm front sum ka cyl
  exact ⟨p,U,t,gp,ht,te,clopen_tube hl cyl,lab,u,
    random.2.2.1.trans u r r' inside.1 hv hr uv vr,inside⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
