import Formalizations.UniversalNull.ChargeSupport
import Formalizations.UniversalNull.LawOrder

/-! Removing an event null for every component leaves a detected subevent of every detected event. -/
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
open Forest Insertion Samples
open Samples.Pricing Birth Samples.Average Samples.Mesh
variable (alg : BooleanZF.Boolean_d pairs A R z) (locus : Locus_d pairs A R z U Q)
    (ch : Charge_d pairs w A R z f)
    (live : ∀ x r, ent x r f → NonzeroValue_d M r → M.mem x Q)
variable (res : Restricted_d M Q R V) (oq : Cond_order_d M Q V Q)
    (reg : Regular_d M Q V C S o) (big : BooleanZF.Cba_d pairs C S o)
variable (family : Detecting_d pairs w A R z Q T)

include hw alg ch in
theoremₛ weak_mono (xr : ent x r f) (ys : ent y s f) (xy : ent x y R) : ValueLE_d M r s := by
  obtain_dep ⟨_,_,ff⟩ := ch.1
  have hx := ff.input_mem_of_pairMember xr
  have hy := ff.input_mem_of_pairMember ys
  obtain_dep ⟨n,neg⟩ := alg.imp _ _ hx alg.bot_mem
  obtain_dep ⟨d,m⟩ := alg.meet _ _ hy neg.1
  obtain ⟨dis,join⟩ := divide_event Z hw alg hy hx neg
    (BooleanZF.meet_comm_d pairs (BooleanZF.meet_of_le_l pairs alg.order hx hy xy)) m
  obtain_dep ⟨t,_,dt⟩ := ff.2.2 _ m.1
  have hr := (ch.2.1 _ _ xr).1
  have hs := (ch.2.1 _ _ ys).1
  have ht := (ch.2.1 _ _ dt).1
  apply from_error hr hs (1+1 : Mesh Z hw)
  intro k
  exact le_trans (le_add_of_nonneg_right (Mesh.nonneg _))
    (sum_error hr ht hs (ch.2.2 _ _ _ _ _ _ xr dt ys dis join) k).1

include family

theoremₛ detected_member (hx : M.mem x Q) : M.mem x A ∧ x ≠ z := by
  obtain_dep ⟨f,hf,r,xr,n,k,nk,i,ik⟩ := (family.2.2.2 _).mp hx
  have ch := family.2.2.1 _ hf
  obtain_dep ⟨_,_,ff⟩ := ch.1
  exact ⟨ff.input_mem_of_pairMember xr,fun eq => (ch.2.1 _ _ xr).2.1 eq _ _ nk _ ik⟩

include hw alg in
theoremₛ detected_avoid (hx : M.mem x Q) (hy : M.mem y A) (no : ¬ M.mem y Q)
    (neg : BooleanZF.Imp_d pairs A R y z n) (m : BooleanZF.Meet_d pairs A R x n d) :
    M.mem d Q := by
  obtain_dep ⟨f,hf,r,xr,pos⟩ := (family.2.2.2 _).mp hx
  have a := family.2.2.1 _ hf
  obtain_dep ⟨_,_,ff⟩ := a.1
  obtain_dep ⟨b,l⟩ := alg.meet _ _ (ff.input_mem_of_pairMember xr) hy
  obtain_dep ⟨u,_,bu⟩ := ff.2.2 _ l.1
  obtain_dep ⟨s,_,ys⟩ := ff.2.2 _ hy
  obtain_dep ⟨v,_,dv⟩ := ff.2.2 _ m.1
  have hu := (a.2.1 _ _ bu).1
  have hv := (a.2.1 _ _ dv).1
  have hr := (a.2.1 _ _ xr).1
  obtain ⟨dis,join⟩ := divide_event Z hw alg (ff.input_mem_of_pairMember xr) hy neg l m
  refine (family.2.2.2 _).mpr ⟨f,hf,v,dv,?_⟩
  apply Classical.byContradiction
  intro zero
  have le := Laws.add_null Z hw hu hv hr (a.2.2 _ _ _ _ _ _ bu dv xr dis join) zero
  have pu := le_positive Z hw hr hu le pos
  have le' := weak_mono Z hw alg a bu ys (BooleanZF.meet_bounds_d pairs alg.order l).2
  exact no ((family.2.2.2 _).mpr ⟨f,hf,s,ys,le_positive Z hw hu (a.2.1 _ _ ys).1 le' pu⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
