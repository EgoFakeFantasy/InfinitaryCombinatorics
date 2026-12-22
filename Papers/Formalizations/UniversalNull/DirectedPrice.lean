import Formalizations.UniversalNull.OrderPrice
import Formalizations.UniversalNull.SampleMixture
import Formalizations.UniversalNull.QuotientPanel
import Formalizations.UniversalNull.FiniteState

/-! A countable cover by directed sets gives a strictly positive charge on the completion. -/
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

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate RowState_d / rowState_m (Y n H C A R z) bound in M using I₀ :=
  ⟪Birth.state_sat_l(A,R,z,Y) ∧ ∀ p ∈ C, entry_sat_l(n,p,H) →
    ∀ x ∈ A, p ∈ x → x ∈ Y⟫

include hw in
theoremₛ directed_price (oc : Cond_order_d M C V C) (res : Restricted_d M C S V)
    (cover : ∀ p, M.mem p C → ∃ n, M.mem n w ∧ ent n p H)
    (live : ∀ n, M.mem n w → ∃ p, M.mem p C ∧ ent n p H)
    (dir : ∀ n, M.mem n w → ∀ p, M.mem p C → ent n p H →
      ∀ q, M.mem q C → ent n q H → ∃ r, M.mem r C ∧ ent n r H ∧ ent r p S ∧ ent r q S) :
    OrderPrice_d pairs w C V := by
  obtain_dep ⟨A,R,z,fam,empty,ord,alg⟩ := ropen_completion_l zf oc
  have reg : Regular_d M C V A R z := ⟨fam,empty,ord⟩
  obtainₛ B,pb := ⟪𝒫(A)⟫
  let ρ := (((((Definable.nilEnv w).push z).push R).push A).push C).push H
  let φ : BinarySchema 5 := {code := closedₛ[rowState_m_freeClosed] rowState_m}
  have read n Y : φ.denote ρ n Y ↔ RowState_d pairs Y n H C A R z :=
    readₛ rowState_sat_l pairs Z.1 ((ρ.push n).push Y)
  obtain_dep ⟨F,ff,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := B) (by
    intro n hn
    obtainₛ W,cut := ⟪p ∈ C | entry_sat_l(n,p,H)⟫
    have base : Birth.Base_d M C S C W := by
      obtain_dep ⟨p,hp,np⟩ := live n hn
      refine ⟨fun _ h => ((cut _).mp h).1,fun h => proper Z ((cut _).mp h).1 rfl,
        ⟨p,(cut _).mpr ⟨hp,np⟩⟩,?_⟩
      intro q hq r hr
      obtain ⟨qc,nq⟩ := (cut _).mp hq
      obtain ⟨rc,nr⟩ := (cut _).mp hr
      obtain_dep ⟨s,hs,ns,sq,sr⟩ := dir n hn q qc nq r rc nr
      exact ⟨s,(cut _).mpr ⟨hs,ns⟩,sq,sr⟩
    obtain_dep ⟨Y,st,keep⟩ := extend_directed Z hw res reg alg base base.1
    exact ⟨Y,(pb Y).mpr st.1.1,(read n Y).mpr ⟨st,fun _ hp np => keep _ ((cut _).mpr ⟨hp,np⟩)⟩⟩)
  have get n Y ny := (read n Y).mp (law n Y ny)
  have panel : Panel_d pairs A R z w F := ⟨B,pb,ff,fun n Y ny => (get n Y ny).1⟩
  obtain_dep ⟨J,I,L,G,_,tr,pan,_,pos,_⟩ :=
    mixture_in_model Z w A R z F hw (finitary Z alg) panel (by
      intro x hx ne
      obtain_dep ⟨p,px⟩ := nonempty_open Z reg ne
      have hp := (((fam x).mp hx).1 p px).1
      obtain_dep ⟨n,hn,np⟩ := cover p hp
      obtain_dep ⟨Y,_,ny⟩ := ff.2.2 n hn
      exact ⟨n,hn,Y,ny,(get n Y ny).2 p hp np x hx px⟩)
  obtain_dep ⟨_,f,_,_,prob,_⟩ := averaging_in_model Z w A R z J I L G hw (finitary Z alg) pan tr pos
  exact ⟨A,R,z,f,reg,alg,prob⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
