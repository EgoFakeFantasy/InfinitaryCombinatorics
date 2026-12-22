import Formalizations.UniversalNull.MotionFloor
import Formalizations.UniversalNull.FloorHit

/-! Choose the base condition before the chart or group element. Both conclusions are lower bounds on a single actual price table. -/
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
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ F₀ G₀ k₀ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (adm : Admissible_d pairs w P h l)
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X₁)
open BooleanZF Samples Samples.Mesh Birth
variable {χ π Γ χ₀ : M.Domain}

variable (Λ₀ : kpair_convention_l.Interpretation M) in
set_predicate UniformFloors_d / uniformFloors_m (w P z B R D V Φ Ψ T) in M using Λ₀ :=
  ⟪∀ X ∈ D, ¬ Formula.satisfies_extensionalEq_iff_eq(X,z) → ∃ p ∈ B,
    (∀ n a U h l A g r χ Y y L,
      prefixChart_sat_l(w,P,n,a,U,h,l,A,g) → entry_sat_l(A,r,Ψ) →
      inputChange_sat_l(P,D,V,z,Φ,Ψ,g,r,χ) → entry_sat_l(X,Y,V) → entry_sat_l(X,r,V) →
      entry_sat_l(Y,y,χ) → rpr_sat_l(B,R,B,p,L) → markFloor_sat_l(w,T,y,L)) ∧
    ∀ h l γ τ π y q L, RandomInput.admissible_sat_l(w,P,h,l) →
      aut_sat_l(B,R,B,π) → (∀ u v, entry_sat_l(u,v,π) ↔ u ∈ B ∧ entry_sat_l(v,u,γ)) →
      aut_sat_l(D,V,D,τ) → inputMotion_sat_l(w,P,B,Φ,Ψ,γ,τ,l) →
      entry_sat_l(X,y,τ) → entry_sat_l(p,q,γ) →
      rpr_sat_l(B,R,B,q,L) → markFloor_sat_l(w,T,y,L)⟫

include hw py onto stage part table in
theoremₛ uniform_floors : UniformFloors_d pairs w P z B R D V Φ Ψ X₁ := by
  have st := stage
  obtain_dep ⟨_,_,_,base,_⟩ := st
  have tab : Pricing.Table_d M w D K X₁ := by
    obtain_dep ⟨_,_,_,_,_,_,_,tt⟩ := table
    exact tt
  intro X hx nz
  obtain_dep ⟨m,hm,d,hd,pos,L,mark,live⟩ := actual_live Z enum onto stage table _ hx nz
  have hl := mark_mem tab hx hm hd mark
  obtain_dep ⟨p,pl⟩ := nonempty_open Z base live
  have op := (base.1 _).mp hl
  have hp := (op.1 p pl).1
  let i : Mesh Z hw := ⟨m,hm⟩
  refine ⟨p,hp,?_,?_⟩
  · intro n a U h l A g r χ Y y W chart ar change xy xr yy pw
    obtain_dep ⟨j,hj,low⟩ := mark_floor Z hw py stage enum onto change table chart ar xy xr yy i hd pos mark
    exact ⟨j,hj,fun _ hv _ mk ⟨q,qw,qv⟩ => low _ hv _ mk ⟨q,pw.2.2 _ op pl _ qw,qv⟩⟩
  intro h l γ τ π y q W adm aut rev lifted mot xy pq qw
  exact motion_floor Z hw py enum onto stage part adm table aut rev lifted mot
    hx i hd pos mark pl pq (mot.1 _ hp _ pq) qw xy

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
