import Formalizations.UniversalNull.LawOrder
import Formalizations.UniversalNull.BorelLaw

/-! For each threshold r, the open region is the union of all clopen cuts of mass strictly less than r. -/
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

variable (ma : Law_d pairs w P μ) (mb : Law_d pairs w P ν)
    (cc : Cuts_d M w P C)

include hw ma in
theoremₛ negligible (xu : ent X u μ) (yr : ent Y r μ) (sub : M.MemberSubset Y X)
    (one : ∀ x, M.mem x X → ¬ M.mem x Y → ∀ y, M.mem y X → ¬ M.mem y Y → x = y) :
    ValueLE_d M u r := by
  obtainₛ V,cut := ⟪x ∈ X | x ∉ Y⟫
  obtain ⟨s,vs⟩ := ma.1 V (borel_minus Z hw (borel Z ma xu) (borel Z ma yr) cut)
  apply add_null Z hw (price Z ma yr) (price Z ma vs) (price Z ma xu)
    (subtract Z ma xu yr vs sub cut)
  apply diffuse Z ma vs
  intro x xv y yv
  exact one _ ((cut x).mp xv).1 ((cut x).mp xv).2 _ ((cut y).mp yv).1 ((cut y).mp yv).2

include hw ma mb in
theoremₛ complement_le (xr : ent X r μ) (ys : ent Y s ν) (ui : ent U i μ) (vj : ent V j ν)
    (cu : Minus_d M P X U) (cv : Minus_d M P Y V) (le : ValueLE_d M s r) : ValueLE_d M i j := by
  have borP := borel_open Z (open_of_clopen (full hw P))
  obtain ⟨t,pt⟩ := ma.1 P borP
  obtain ⟨k,pk⟩ := mb.1 P borP
  exact cancel_mass Z hw (price Z ma xr) (price Z ma ui) (price Z ma pt)
    (price Z mb ys) (price Z mb vj) (price Z mb pk)
    (subtract Z ma pt xr ui (borel Z ma xr).1 cu)
    (subtract Z mb pk ys vj (borel Z mb ys).1 cv) le (normalized Z mb pk (price Z ma pt))

include hw ma in
theoremₛ equal_nested (xr : ent X r μ) (ys : ent Y s μ) (sub : M.MemberSubset X Y)
    (le : ValueLE_d M s r) (cut : Minus_d M Y X U) (ut : ent U t μ) :
    ¬ NonzeroValue_d M t :=
  zero_difference Z hw (price Z ma xr) (price Z ma ut) (price Z ma ys)
    (subtract Z ma ys xr ut sub cut) le

section
variable (M : Structure.{u})
set_predicate Short_d / short_m (μ r K) in M :=
  ⟪∃ s, entry_sat_l(K,s,μ) ∧ ¬ valueLE_sat_l(r,s)⟫
set_predicate Region_d / region_m (C μ r U) in M :=
  ⟪∀ x, x ∈ U ↔ ∃ K ∈ C, Short_d(μ,r,K) ∧ x ∈ K⟫
end

include Z cc in
theoremₛ region (μ r : M.Domain) : ∃ U, Region_d M C μ r U := by
  obtainₛ U,cut := ⟪x ∈ P | ∃ K ∈ C, Laws.short_sat_l(μ,r,K) ∧ x ∈ K⟫
  refine ⟨U,fun x => (cut _).trans ⟨And.right,fun e => ⟨?_,e⟩⟩⟩
  obtain ⟨K,kc,_,xk⟩ := e
  exact ((cc K).mp kc).1.1 _ xk

include cc in
theoremₛ region_open (hu : Region_d M C μ r U) : Open_d M w P U := by
  constructor
  · intro x h
    obtain ⟨K,kc,_,xk⟩ := (hu _).mp h
    exact ((cc _).mp kc).1.1 x xk
  intro x h
  obtain ⟨K,kc,sm,xk⟩ := (hu _).mp h
  obtain ⟨n,hn,b⟩ := (open_of_clopen ((cc _).mp kc).1).2 x xk
  exact ⟨n,hn,fun y hy xy => (hu _).mpr ⟨K,kc,sm,b y hy xy⟩⟩

include hw ma in
theoremₛ short_mono (hr : val r) (hs : val s) (le : ValueLE_d M r s)
    (a : Short_d M μ r K) : Short_d M μ s K := by
  obtain ⟨v,kv,gt⟩ := a
  exact ⟨v,kv,fun h => gt (transitive Z hw hr hs (price Z ma kv) le h)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
