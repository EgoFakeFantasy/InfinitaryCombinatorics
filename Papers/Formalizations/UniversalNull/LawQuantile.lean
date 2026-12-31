import Formalizations.UniversalNull.CutMass
import Formalizations.UniversalNull.CutPoint

/-! An internal quantile map between two atomless laws. The endpoint case assigns the full cut to every source point, even at total mass one. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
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
variable (hw : M.IsOmega w) (py : pow P w)
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh
local_alias "val" => UnitReal_d pairs w
local_alias "bor" => Borel_d pairs w P

section
variable (M : Structure.{u})
set_predicate Accept_d / accept_m (P C μ ν x K) in M :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(K,P) ∨
    ∃ r, entry_sat_l(K,r,ν) ∧ ∃ L ∈ C, Laws.short_sat_l(μ,r,L) ∧ x ∈ L⟫
set_predicate Choice_d / choice_m (P C μ ν x y) in M :=
  ⟪y ∈ P ∧ ∀ K ∈ C, y ∈ K ↔ Accept_d(P,C,μ,ν,x,K)⟫
end

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Quantile_d / quantile_m (P C μ ν f) in M using I₀ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,P,P) ∧
    ∀ x y, entry_sat_l(x,y,f) → Laws.choice_sat_l(P,C,μ,ν,x,y)⟫

variable (ma : Law_d pairs w P μ) (mb : Law_d pairs w P ν)
    (cc : Cuts_d M w P C)

include hw py ma mb cc in
theoremₛ quantile : ∃ f, Quantile_d pairs P C μ ν f := by
  obtainₛ f,ff,read := ⟪x ∈ P ↦ y ∈ P | Laws.choice_sat_l(P,C,μ,ν,x,y)⟫ using pairs
  case total =>
    intro x xp
    obtainₛ J,cut := ⟪K ∈ C | Laws.accept_sat_l(P,C,μ,ν,x,K)⟫
    have high := (cut P).mpr ⟨full_cut hw cc,.inl rfl⟩
    have low : ∀ K, (∀ y, ¬ M.mem y K) → ¬ M.mem K J := by
      intro K e kj
      rcases ((cut K).mp kj).2 with rfl | ⟨r,kr,L,_,⟨s,ls,out⟩,_⟩
      · exact e _ xp
      exact out (lower_zero Z hw (price Z mb kr) (price Z ma ls)
        (diffuse Z mb kr (fun y h => (e y h).elim)))
    have up : ∀ A B, M.mem A C → M.mem B C → M.MemberSubset A B → M.mem A J → M.mem B J := by
      intro A B _ bc ab aj
      apply (cut B).mpr
      refine ⟨bc,?_⟩
      rcases ((cut A).mp aj).2 with rfl | ⟨r,ar,L,lc,small,xl⟩
      · exact .inl (Z.1.eq_of_same_members _ _ fun y => ⟨((cc B).mp bc).1.1 y,ab y⟩)
      obtain ⟨s,bs⟩ := mb.1 B (borel_open Z (open_of_clopen ((cc B).mp bc).1))
      exact .inr ⟨s,bs,L,lc,short_mono Z hw ma (price Z mb ar) (price Z mb bs)
        (mono Z hw mb ar bs ab) small,xl⟩
    obtain ⟨y,yp,bit⟩ := cut_point Z hw py cc high low up
    exact ⟨y,yp,fun K kc => (bit K kc).trans ((cut _).trans ⟨And.right,fun h => ⟨kc,h⟩⟩)⟩
  case unique =>
    rintro x _ y z ⟨yp,a⟩ ⟨zp,b⟩
    exact separate Z hw py yp zp fun K k => (a _ ((cc _).mpr k)).trans (b _ ((cc _).mpr k)).symm
  case bound => exact fun _ _ _ e => e.1
  exact ⟨f,ff,fun _ _ e => ((read _ _).mp e).2⟩

variable (qf : Quantile_d pairs P C μ ν f)
include mb qf in
theoremₛ quantile_region (kc : M.mem K C) (kr : ent K r ν) (proper : K ≠ P) (xy : ent x y f)
    (hu : Region_d M C μ r U) : M.mem y K ↔ M.mem x U := by
  rw [(qf.2 x y xy).2 K kc,hu x]
  constructor
  · intro h
    obtain ⟨s,ks,rest⟩ := h.resolve_left proper
    exact unique Z mb ks kr ▸ rest
  exact fun h => .inr ⟨r,kr,h⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
