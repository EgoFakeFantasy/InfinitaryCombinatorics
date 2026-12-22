import Formalizations.UniversalNull.QuantilePush

/-! Borel sets of probability zero form a sigma ideal for any law in the model. -/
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

variable (M : Structure.{u}) in
set_predicate Negligible_d / negligible_m (μ X) in M :=
  ⟪∃ r, entry_sat_l(X,r,μ) ∧ ¬ nonzeroValue_sat_l(r)⟫

variable (ma : Law_d pairs w P μ) (mb : Law_d pairs w P ν)
    (cc : Cuts_d M w P C)

include ma in
theoremₛ small_borel (small : Negligible_d M μ X) : bor X := by
  obtain ⟨_,r,_⟩ := small
  exact borel Z ma r

include hw ma in
theoremₛ small_subset (sm : Negligible_d M μ X) (b : bor Y) (sub : M.MemberSubset Y X) :
    Negligible_d M μ Y := by
  obtain ⟨r,xr,nr⟩ := sm
  obtain ⟨s,ys⟩ := ma.1 _ b
  exact ⟨s,ys,fun pos => nr (le_positive Z hw (price Z ma ys) (price Z ma xr)
    (mono Z hw ma ys xr sub) pos)⟩

include hw ma in
theoremₛ small_pair (a : Negligible_d M μ A) (b : Negligible_d M μ B)
    (join : ∀ x, M.mem x X ↔ M.mem x A ∨ M.mem x B) : Negligible_d M μ X := by
  have ba := small_borel Z ma a
  obtain ⟨t,xt⟩ := ma.1 X (borel_pair Z hw ba (small_borel Z ma b) join)
  obtainₛ U,cut := ⟪x ∈ X | x ∉ A⟫
  have ub : M.MemberSubset U B := fun x h => ((join x).mp ((cut x).mp h).1).resolve_left ((cut x).mp h).2
  obtain ⟨s,us,ns⟩ := small_subset Z hw ma b (borel_minus Z hw (borel Z ma xt) ba cut) ub
  obtain ⟨r,ar,nr⟩ := a
  have le := add_null Z hw (price Z ma ar) (price Z ma us) (price Z ma xt)
    (subtract Z ma xt ar us (fun _ h => (join _).mpr (.inl h)) cut) ns
  exact ⟨t,xt,fun pos => nr (le_positive Z hw (price Z ma xt) (price Z ma ar) le pos)⟩

include ma in
theoremₛ small_empty (emp : ∀ x, ¬ M.mem x X) : Negligible_d M μ X := by
  have b : bor X := borel_open Z ⟨fun x h => (emp x h).elim,fun x h => (emp x h).elim⟩
  obtain ⟨r,xr⟩ := ma.1 X b
  exact ⟨r,xr,diffuse Z ma xr (fun x h => (emp x h).elim)⟩

include hw ma in
theoremₛ small_finite (fin : Finite_d pairs w F) (un : M.IsUnionOf U F)
    (each : ∀ X, M.mem X F → Negligible_d M μ X) : Negligible_d M μ U := by
  obtainₛ T,power := ⟪𝒫(F)⟫
  obtainₛ H,cut := ⟪G ∈ T | ∀ V, Formula.satisfies_isUnion_iff(V,G) → Laws.negligible_sat_l(μ,V)⟫
  apply Forest.finite_requirements Z hw fin power
    (good := fun G => ∀ V, M.IsUnionOf V G → Negligible_d M μ V) cut _ _ U un
  · intro G e V r
    apply small_empty Z ma
    intro x xv
    obtain ⟨Y,hy,_⟩ := (r x).mp xv
    exact e _ hy
  intro G A L _ af ih ins V v
  obtainₛ W,u := ⟪⋃G⟫
  apply small_pair Z hw ma (ih _ u) (each _ af)
  intro x
  rw [v x,u x]
  constructor
  · rintro ⟨T,ht,xt⟩
    rcases (ins T).mp ht with tg|rfl
    · exact .inl ⟨T,tg,xt⟩
    exact .inr xt
  rintro (⟨T,tg,xt⟩|xa)
  · exact ⟨T,(ins _).mpr (.inl tg),xt⟩
  exact ⟨A,(ins _).mpr (.inr rfl),xa⟩

include hw ma in
theoremₛ small_countable (cnt : card F w) (un : M.IsUnionOf U F)
    (each : ∀ X, M.mem X F → Negligible_d M μ X) : Negligible_d M μ U := by
  obtain ⟨R,count,rise,u,parts⟩ := countable_run Z hw cnt un
  obtain ⟨o,emp,_⟩ := hw.1.1
  obtain ⟨t,ot,zt⟩ := small_empty Z ma emp
  obtain ⟨r,ur⟩ := ma.1 U (borel_union Z cnt (fun X h => small_borel Z ma (each X h)) un)
  refine ⟨r,ur,fun p => zt (le_positive Z hw (price Z ma ur) (price Z ma ot)
    (continuous Z ma count rise u ur (price Z ma ot) ?_) p)⟩
  intro X xr
  obtain ⟨G,gf,fin,ux⟩ := parts X xr
  obtain ⟨s,xs,zs⟩ := small_finite Z hw ma fin ux (fun Y h => each Y (gf _ h))
  exact ⟨s,xs,lower_zero Z hw (price Z ma xs) (price Z ma ot) zs⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
