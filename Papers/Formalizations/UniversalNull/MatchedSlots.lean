import Formalizations.UniversalNull.PoolMarks
import Formalizations.UniversalNull.EvaluationPoints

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
open RandomInput
variable (e : M.Domain → (atD Ω).Domain) (chk : chkD Ω e)
    (inj : Function.Injective e) (full : ∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y)
    {U' S' A' T' : (atD Ω).Domain}
    (src : ∀ y, (atD Ω).mem y U' ↔ ∃ u, M.mem u C ∧ Accepted M f Ω u ∧ e u = y)
    (rs : Restricted_d (atD Ω) U' (e S) S')
    (step : Two_step_d M D V D b A T W C S)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (va : valD Ω A A') (vt : valD Ω T T') (ot : Cond_order_d (atD Ω) A' T' A')
local_alias "nen" => Entry_d (atD Ω)
variable {Λ : M.Domain}
    (names : FactorNames_d M D V A T t)
    (ck : Check_d M b w k)
    (gb : Ω b)

variable (M : Structure.{u}) in
set_predicate MatchedSlots_d / matchedSlots_m (w P D V b A t k C E R d F r l X Λ) in M :=
  ⟪∀ u v, entry_sat_l(u,v,Λ) ↔ ∃ Y, CantorMass.clopen_sat_l(w,P,Y) ∧
    slot_sat_l(D,V,b,A,t,k,Y,C,u) ∧ slot_sat_l(E,R,d,F,r,l,Y,X,v)⟫

include Z in
theoremₛ matched_slots (w P D V b A t k C E R d F r l X : M.Domain) :
    ∃ Λ, MatchedSlots_d M w P D V b A t k C E R d F r l X Λ := by
  obtainₛ B,cut := ⟪C ∪ X⟫
  obtainₛ Λ,graph,read := ⟪u,v ∈ B | ∃ Y, CantorMass.clopen_sat_l(w,P,Y) ∧
    slot_sat_l(D,V,b,A,t,k,Y,C,u) ∧ slot_sat_l(E,R,d,F,r,l,Y,X,v)⟫ using pairs
  refine ⟨Λ,fun u v => (read _ _).trans ⟨fun h => h.2.2,?_⟩⟩
  rintro ⟨Y,cl,one,two⟩
  exact ⟨(cut _).mpr (.inl one.1),(cut _).mpr (.inr two.1),Y,cl,one,two⟩

include od gen chk inj full step names ck gb in
theoremₛ matched_below {P' k' : (atD Ω).Domain}
    (vp : valD Ω t P')
    (marks : MatchedSlots_d M w P D V b A t k C E R d F r l X Λ)
    (points : ∀ u p s y i, M.mem u C → Ω p → KPair_d M u p s → valD Ω s y →
      (nen (e u) i k' ↔ Rpr_d A' T' A' y i))
    (total : ∀ u p s, M.mem u C → Ω p → KPair_d M u p s → ∃ i, nen (e u) i k') :
    MarksBelow e w P E R d F r l X Λ P' A' T' k' := by
  intro u v uv
  obtain_dep ⟨x,y,xy,rfl,rfl⟩ := image_entry_pull_l kp (ezD gen).1 e inj full uv
  obtain_dep ⟨Y,cl,one,two⟩ := (marks _ _).mp xy
  obtain_dep ⟨_,s,_,xs,_⟩ := one.2
  have ns : Name_d M D s := ⟨W,((two_step_mem_l step xs).mp one.1).1,step.closed⟩
  obtain_dep ⟨Y',vy⟩ := name_value_l (R := V) (z := D) (U := Ω) ns
  obtain_dep ⟨i,xi⟩ := total _ _ _ one.1 gb xs
  exact ⟨Y,y,Y',i,cl,two,rfl,slot_spans Z od ck one xs names.1 gb gen e chk vp vy,xi,
    (points _ _ _ _ _ one.1 gb xs vy).mp xi⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
