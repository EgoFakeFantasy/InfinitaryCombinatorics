import Formalizations.UniversalNull.BooleanBudget
import Formalizations.UniversalNull.PetalBounds

/-! One internal sequence of length omega-one suffices for closure, even in a nonstandard ground model. -/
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
open Forest Insertion Samples BooleanZF Compression Support
open RandomInput
variable (alg : Cba_d pairs B S z) (cc : Ccc_d M pairs w B S z)
    (ia : M.IsInfiniteCardinal pairs w a) (sa : Ground.Level_d pairs w a)
    (reg : M.IsRegularCardinal pairs a)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate HullMove_d / hullMove_m (Y s w a B S z X) bound in M using I₀ :=
  ⟪Y ⊆ B ∧ Formula.satisfies_cardinalLessOrEqual_iff(Y,a) ∧ ∃ E, X ⊆ E ∧
    (∀ i U, entry_sat_l(i,U,s) → U ⊆ E) ∧ hullStep_sat_l(w,B,S,z,E,Y)⟫

include hw alg ia sa in
theoremₛ hull_layers (xb : M.MemberSubset X B) (size : card X a) :
    ∃ H, M.MemberSubset X H ∧ M.MemberSubset H B ∧ card H a ∧
      ∀ I, M.MemberSubset I H → card I w → ∃ E, M.MemberSubset I E ∧ HullStep_d pairs w B S z E H := by
  have ra := ZFC.cardinal_succ_regular_l pairs Z hw
    ⟨ZF.omega_cardinal_l pairs zf hw,CantorMass.refl Z w⟩ sa.1
  obtainₛ P,power := ⟪𝒫(B)⟫
  let ρ := ((((((Definable.nilEnv X).push X).push z).push S).push B).push a).push w
  let φ : BinarySchema 6 := {code := closedₛ[hullMove_m_freeClosed] hullMove_m}
  have read s Y : φ.denote ρ s Y ↔ HullMove_d pairs Y s w a B S z X :=
    readₛ hullMove_sat_l pairs Z.1 ((ρ.push s).push Y)
  have play {s i} (h : M.IsRecursiveSequence pairs (φ.denote ρ) s i) :
      fn s i P ∧ ∀ j Y, ent j Y s → card Y a ∧ ∃ E, M.MemberSubset X E ∧
        (∀ l U, M.mem l j → ent l U s → M.MemberSubset U E) ∧ HullStep_d pairs w B S z E Y := by
    have prev j Y (jy : ent j Y s) : M.mem Y P ∧ card Y a ∧ ∃ E, M.MemberSubset X E ∧
        (∀ l U, M.mem l j → ent l U s → M.MemberSubset U E) ∧ HullStep_d pairs w B S z E Y := by
      obtain_dep ⟨v,cut,go⟩ := h.2 j ((h.1.2.2 j).mpr ⟨Y,jy⟩) Y jy
      obtain_dep ⟨yb,sy,E,xe,old,next⟩ := (read v Y).mp go
      exact ⟨(power _).mpr yb,sy,E,xe,fun l U lj lu => old l U ((cut.2 l U).mpr ⟨lj,lu⟩),next⟩
    refine ⟨⟨h.1.2.1,h.1.2.2,?_⟩,fun _ _ jy => (prev _ _ jy).2⟩
    intro j hj
    obtain_dep ⟨Y,jy⟩ := (h.1.2.2 _).mp hj
    exact ⟨Y,(prev _ _ jy).1,jy⟩
  have pool {s i} (h : M.IsRecursiveSequence pairs (φ.denote ρ) s i) (si : card i a) :
      ∃ H, M.MemberSubset H B ∧ card H a ∧ ∀ x, M.mem x H ↔ ∃ j Y, ent j Y s ∧ M.mem x Y := by
    obtain ⟨ff,all⟩ := play h
    obtainₛ G,ran := ⟪ranₛ(s)⟫ via ff.1,ff.2.1
    obtainₛ H,un := ⟪⋃G⟫
    refine ⟨H,?_,ZFC.infinite_union_l pairs Z hw ia
      (CantorMass.trans Z (family_size Z ff ran) si) un ?_,?_⟩
    · intro x hx
      obtain_dep ⟨Y,yg,xy⟩ := (un _).mp hx
      obtain_dep ⟨_,jy⟩ := (ran _).mp yg
      exact (power _).mp (ff.output_mem_of_pairMember jy) _ xy
    · intro Y yg
      obtain_dep ⟨_,jy⟩ := (ran _).mp yg
      exact (all _ _ jy).1
    intro x
    refine (un _).trans ?_
    constructor
    · rintro ⟨Y,yg,xy⟩
      obtain_dep ⟨j,jy⟩ := (ran _).mp yg
      exact ⟨j,Y,jy,xy⟩
    exact fun ⟨j,Y,jy,xy⟩ => ⟨Y,(ran _).mpr ⟨j,jy⟩,xy⟩
  obtain_dep ⟨s,hs⟩ := ZFC.transfinite_dependent_choice_l pairs Z hw ra.1.1 φ ρ (by
    intro i v hi hv
    obtain_dep ⟨U,ub,su,get⟩ := pool hv (CantorMass.inc Z (ra.1.1.transitive.memberSubset hi))
    obtainₛ E,un := ⟪X ∪ U⟫
    obtain_dep ⟨Y,yb,sy,next⟩ := boolean_budget Z hw alg ia sa
      (fun x hx => ((un _).mp hx).elim (xb x) (ub x)) (ZF.infinite_union_two_l pairs zf hw ia size su un)
    exact ⟨Y,(read _ _).mpr ⟨yb,sy,E,fun _ hx => (un _).mpr (.inl hx),
      fun j V jv x hx => (un _).mpr (.inr ((get _).mpr ⟨j,V,jv,hx⟩)),next⟩⟩)
  obtain_dep ⟨H,hb,sh,get⟩ := pool hs (CantorMass.refl Z a)
  obtain ⟨ff,all⟩ := play hs
  refine ⟨H,?_,hb,sh,?_⟩
  · obtain_dep ⟨Y,_,wy⟩ := ff.2.2 w sa.1.2.1
    obtain_dep ⟨_,E,xe,_,next⟩ := all _ _ wy
    exact fun x hx => (get _).mpr ⟨w,Y,wy,next.1 _ (xe _ hx)⟩
  intro I ih cnt
  obtain_dep ⟨j,hj,above⟩ := reach_small Z ra sa.1.2.1 cnt (s := s) (by
    intro x hx
    obtain_dep ⟨i,Y,iy,xy⟩ := (get _).mp (ih _ hx)
    exact ⟨i,ff.input_mem_of_pairMember iy,Y,iy,xy⟩)
  obtain_dep ⟨Y,_,jy⟩ := ff.2.2 _ hj
  obtain_dep ⟨_,E,_,prev,next⟩ := all _ _ jy
  have yh : M.MemberSubset Y H := fun _ h => (get _).mpr ⟨j,Y,jy,h⟩
  refine ⟨E,?_,fun _ h => yh _ (next.1 _ h),
    fun _ h c _ p => yh _ (next.2.1 _ h c _ p),
    fun _ hx _ hy _ m => yh _ (next.2.2.1 _ hx _ hy _ m),
    fun _ hx _ n => yh _ (next.2.2.2 _ hx _ n)⟩
  intro x hx
  obtain_dep ⟨i,ij,V,iv,xv⟩ := above _ hx
  exact prev _ _ ij iv _ xv

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
