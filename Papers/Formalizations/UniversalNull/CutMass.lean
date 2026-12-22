import Formalizations.UniversalNull.LowRegion

/-! The two countable chains cover the space up to at most one point. Only atomlessness is used to discard the possible gap. -/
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

include hw py ma cc in
theoremₛ region_gap (hu : Region_d M C μ r U) (cv : Minus_d M P U V)
    (fam : ∀ Y, M.mem Y F ↔ ∃ K, M.mem K C ∧ ¬ Short_d M μ r K ∧ Minus_d M P K Y)
    (un : M.IsUnionOf W F) (vt : ent V t μ) (ws : ent W s μ) : ValueLE_d M t s := by
  have bit x (xv : M.mem x V) (nx : ¬ M.mem x W) K (kc : M.mem K C) :
      M.mem x K ↔ ¬ Short_d M μ r K := by
    obtain ⟨xp,n⟩ := (cv _).mp xv
    refine ⟨fun xk lt => n ((hu x).mpr ⟨K,kc,lt,xk⟩),?_⟩
    intro h
    obtainₛ Y,cy := ⟪y ∈ P | y ∉ K⟫
    exact Classical.byContradiction fun out =>
      nx ((un _).mpr ⟨Y,(fam _).mpr ⟨K,kc,h,cy⟩,(cy _).mpr ⟨xp,out⟩⟩)
  obtainₛ T,join := ⟪V ∪ W⟫
  obtain ⟨i,ti⟩ := ma.1 _ (borel_pair Z hw (borel Z ma vt) (borel Z ma ws) join)
  have le := mono Z hw ma vt ti (fun _ h => (join _).mpr (.inl h))
  refine transitive Z hw (price Z ma vt) (price Z ma ti) (price Z ma ws) le
    (negligible Z hw ma ti ws (fun _ h => (join _).mpr (.inr h)) ?_)
  intro x xt nx y yt ny
  have xv := ((join x).mp xt).resolve_right nx
  have yv := ((join y).mp yt).resolve_right ny
  apply separate Z hw py ((cv _).mp xv).1 ((cv _).mp yv).1
  intro K k
  exact (bit _ xv nx K ((cc _).mpr k)).trans (bit _ yv ny K ((cc _).mpr k)).symm

include hw py ma mb cc in
theoremₛ region_mass (xr : ent X r ν) (hu : Region_d M C μ r U) (ut : ent U t μ) :
    ValueEq_d M t r := by
  have hr := price Z mb xr
  refine ⟨region_upper Z hw py ma cc hr hu ut,?_⟩
  obtainₛ V,cv := ⟪x ∈ P | x ∉ U⟫
  obtainₛ Y,cy := ⟪x ∈ P | x ∉ X⟫
  obtain ⟨s,vs⟩ := ma.1 _ (borel_comp Z (borel Z ma ut) cv)
  obtain ⟨i,yi⟩ := mb.1 _ (borel_comp Z (borel Z mb xr) cy)
  have inv {A B} (a : bor A) (cut : Minus_d M P A B) : Minus_d M P B A := by
    intro x
    rw [cut x]
    exact ⟨fun h => ⟨a.1 x h,fun g => g.2 h⟩,fun h => Classical.byContradiction fun g => h.2 ⟨h.1,g⟩⟩
  refine complement_le Z hw mb ma yi vs xr ut (inv (borel Z mb xr) cy) (inv (borel Z ma ut) cv) ?_
  obtain ⟨F,count,rise,fam⟩ := large_family Z hw py ma cc hr
  obtainₛ W,un := ⟪⋃F⟫
  have borF : ∀ T, M.mem T F → bor T := by
    intro T tf
    obtain ⟨K,kc,_,comp⟩ := (fam _).mp tf
    exact borel_comp Z (borel_open Z (open_of_clopen ((cc _).mp kc).1)) comp
  obtain ⟨j,wj⟩ := ma.1 W (borel_union Z count borF un)
  refine transitive Z hw (price Z ma vs) (price Z ma wj) (price Z mb yi)
    (region_gap Z hw py ma cc hu cv fam un vs wj)
    (continuous Z ma count rise un wj (price Z mb yi) ?_)
  intro T tf
  obtain ⟨K,kc,nk,comp⟩ := (fam _).mp tf
  obtain ⟨v,kv⟩ := ma.1 K (borel_open Z (open_of_clopen ((cc _).mp kc).1))
  obtain ⟨l,tl⟩ := ma.1 T (borF T tf)
  exact ⟨l,tl,complement_le Z hw ma mb kv xr tl yi comp cy
    (Classical.byContradiction fun lt => nk ⟨v,kv,lt⟩)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
