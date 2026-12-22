import Formalizations.UniversalNull.TableStates
import Formalizations.UniversalNull.CellTruth

/-! From one charge per table to the countable family of high states used in the quotient argument. -/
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
open Forest Insertion Samples Samples.Pricing Samples.Disintegration Birth BooleanZF
variable {Γ Ψ Φ : M.Domain}
open Support
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (src : ReadingBase_d pairs w P W A R z C S c f J U I)
    (dst : ReadingBase_d pairs w P W B L o D V b g G H K)

section
variable (I₀ : kpair_convention_l.Interpretation M)

set_predicate SlotTest_d / slotTest_m (w D V b A R I K E T c t a) in M using I₀ :=
  ⟪a ∈ A ∧ chargeAt_sat_l(E,T,c,t,a,c) ∧ ∃ h F Q,
    Insertion.projection_sat_l(E,T,D,V,h) ∧ section_sat_l(E,T,D,V,h,F) ∧
    composite_sat_l(K,F,Q) ∧ fa_sat_l(w,D,V,b,E,T,h) ∧ cellTruth_sat_l(E,T,c,A,R,t,a,I,Q)⟫

set_predicate CoveredTable_d / coveredTable_m (w D V b A R z I K Y) in M using I₀ :=
  ⟪∃ E T c t U, cond_order_sat_l(E,T,E) ∧ c ∈ E ∧ (∀ q ∈ E, entry_sat_l(q,c,T)) ∧
    namedCharge_sat_l(w,E,T,c,A,R,z,t) ∧ Formula.satisfies_cardinalLessOrEqual_iff(U,w) ∧
    (∀ a ∈ U, slotTest_sat_l(w,D,V,b,A,R,I,K,E,T,c,t,a)) ∧
    ∀ x ∈ Y, ∃ a ∈ U, ∃ d, BooleanZF.meet_sat_d(A,R,x,a,d) ∧ ∃ p ∈ E, chargeAt_sat_l(E,T,c,t,d,p)⟫

set_predicate TablePieces_d / tablePieces_m (N Y w D V b A R z C I K) bound in M using I₀ :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(N,w) ∧
    (∀ X ∈ N, X ⊆ C ∧ highState_sat_l(w,D,V,b,A,R,z,I,K,X)) ∧
    ∀ x ∈ Y, ∃ X ∈ N, x ∈ X⟫

set_predicate CoveredTables_d / coveredTables_m (w D V b A R z C I K N) in M using I₀ :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(N,w) ∧
    (∀ Y ∈ N, Y ⊆ C ∧ coveredTable_sat_l(w,D,V,b,A,R,z,I,K,Y)) ∧
    ∀ x ∈ C, ∃ Y ∈ N, x ∈ Y⟫
end

include hw onto src in
theoremₛ table_pieces (sub : M.MemberSubset Y C) (cov : CoveredTable_d pairs w D V b A R z I K Y) :
    ∃ N, TablePieces_d pairs N Y w D V b A R z C I K := by
  obtain_dep ⟨E,T,l,t,O,oe,hl,high,nt,count,tests,cover⟩ := cov
  obtain_dep ⟨alg,part,_,_,_,_,_,sec,_⟩ := src
  obtainₛ Q,pq := ⟪𝒫(C)⟫
  obtainₛ G,fg,law := ⟪a ∈ O ↦ X ∈ Q | ∀ x, x ∈ X ↔ x ∈ C ∧
    ∃ d, BooleanZF.meet_sat_d(A,R,x,a,d) ∧ ∃ p ∈ E, chargeAt_sat_l(E,T,l,t,d,p)⟫ using pairs
  case total =>
    intro a _
    obtainₛ X,cut := ⟪x ∈ C | ∃ d, BooleanZF.meet_sat_d(A,R,x,a,d) ∧
      ∃ p ∈ E, chargeAt_sat_l(E,T,l,t,d,p)⟫ using pairs
    exact ⟨X,cut⟩
  case unique => exact fun _ _ X Y m n => Z.1.eq_of_same_members _ _ fun x => (m x).trans (n x).symm
  case bound => exact fun _ _ _ ok => (pq _).mpr fun x hx => ((ok x).mp hx).1
  obtainₛ N,ran := ⟪ranₛ(G)⟫ via fg.1,fg.2.1
  refine ⟨N,CantorMass.trans Z (family_size Z fg ran) count,?_,?_⟩
  · intro X hx
    obtain_dep ⟨a,ax⟩ := (ran _).mp hx
    obtain_dep ⟨ha,read⟩ := (law _ _).mp ax
    obtain_dep ⟨mem,live,h,F,P',proj,sct,square,fa,truth⟩ := tests _ ha
    obtain_dep ⟨v,nv,atCell⟩ := cell_name Z hw oe alg hl high enum onto nt live
    refine ⟨(pq _).mp (fg.output_mem_of_pairMember ax),E,T,l,h,F,P',v,oe,hl,high,proj,sct,
      square,fa,nv,(cell_truth Z alg mem atCell part sec).mp truth,?_⟩
    intro x xX
    obtain_dep ⟨xc,d,m,p,hp,hit⟩ := (read _).mp xX
    exact ⟨p,hp,(atCell _ ((part.1 _).mp xc).1 _ m _ hp).mpr hit⟩
  intro x xy
  obtain_dep ⟨a,ha,meet⟩ := cover _ xy
  obtain_dep ⟨X,_,ax⟩ := fg.2.2 _ ha
  exact ⟨X,(ran _).mpr ⟨a,ax⟩,(((law _ _).mp ax).2 _).mpr ⟨sub _ xy,meet⟩⟩

include hw onto src in
theoremₛ split_tables (tables : CoveredTables_d pairs w D V b A R z C I K N) :
    ∃ T, TableStates_d pairs w D V b A R z C I K T := by
  let ρ := (((((((((Definable.nilEnv w).push K).push I).push C).push z).push R).push A).push b).push V).push D |>.push w
  let φ : BinarySchema 10 := {code := closedₛ[tablePieces_m_freeClosed] tablePieces_m}
  have read Y X : φ.denote ρ Y X ↔ TablePieces_d pairs X Y w D V b A R z C I K :=
    readₛ tablePieces_sat_l pairs Z.1 zf ((ρ.push Y).push X)
  obtain_dep ⟨O,F,ff,law⟩ := ZFC.collect_choice_l pairs Z φ ρ N (by
    intro Y hy
    obtain_dep ⟨sub,st⟩ := tables.2.1 _ hy
    obtain_dep ⟨u,good⟩ := table_pieces Z hw enum onto src sub st
    exact ⟨u,(read _ _).mpr good⟩)
  obtainₛ H',ran := ⟪ranₛ(F)⟫ via ff.1,ff.2.1
  obtainₛ T,un := ⟪⋃H'⟫
  have iw : M.IsInfiniteCardinal pairs w w := ⟨ZF.omega_cardinal_l pairs zf hw,CantorMass.refl Z w⟩
  have ok Y X yx := (read _ _).mp (law Y X yx)
  refine ⟨T,ZFC.infinite_union_l pairs Z hw iw (CantorMass.trans Z (family_size Z ff ran) tables.1) un ?_,?_,?_⟩
  · intro X hx
    obtain_dep ⟨Y,yx⟩ := (ran _).mp hx
    exact (ok _ _ yx).1
  · intro x hx
    obtain_dep ⟨X,hx',xx⟩ := (un _).mp hx
    obtain_dep ⟨Y,yx⟩ := (ran _).mp hx'
    exact (ok _ _ yx).2.1 _ xx
  intro a ha
  obtain_dep ⟨Y,hy,ay⟩ := tables.2.2 _ ha
  obtain_dep ⟨X,_,yx⟩ := ff.2.2 _ hy
  obtain_dep ⟨x,xx,ax⟩ := (ok _ _ yx).2.2 _ ay
  exact ⟨x,(un _).mpr ⟨X,(ran _).mpr ⟨Y,yx⟩,xx⟩,ax⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
