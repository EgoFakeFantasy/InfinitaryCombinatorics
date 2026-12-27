import Formalizations.MeetingMADNegativeInner.SlalomMenus

/-! The countably many finite color names of one actual fixed-size raw
packet family have a simultaneous selective slalom. All data are model
objects and all bounds are literal internal powerset cardinalities. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {w U T C P D b Y : M.Domain}

/-- The actual internal slalom width is at most the powerset of the
successor of its coordinate. This is the native form of the
exponential width 2^(j+1) used by finite block recoding. -/
def ExponentialMenus (I : kpair_convention_l.Interpretation M) (w J : M.Domain) : Prop :=
  ∀ j V, M.mem j w → Entry_d M j V J →
    ∃ s B, M.SuccessorOf s j ∧ M.IsPowerSetOf B s ∧ M.CardinalLessOrEqual I V B

/-- Countably many actual finite-valued colorings of an internally
fixed finite raw arity have one selective carrier and one internal
slalom. -/
theoremₛ selective_base_slalom_native (hw : M.IsOmega w)
    (uf : FilterZF.Maximal_d (ℳ := M) w U)
    (free : ∀ V, M.mem V U → ¬ Finite_d pairs w V)
    (select : ∀ R, ∃ H, M.mem H U ∧ HomPair_d M R H)
    (tf : Finite_d pairs w T) (yU : M.mem Y U)
    (pow : M.IsPowerSetOf P w) (prod : M.IsCartesianProduct pairs D P w)
    (fn : M.IsSetFunctionFromTo pairs C D w)
    (bf : M.IsSetFunctionFromTo pairs b w w)
    (bounded : ∀ p j v k, TableValue_d M C p j v → Entry_d M j k b → M.mem v k) :
    ∃ H J, M.mem H U ∧ M.MemberSubset H Y ∧ M.IsSetFunctionFromTo pairs J w P ∧
      ExponentialMenus pairs w J ∧
      ∀ p, M.MemberSubset p H → M.Equinumerous pairs T p →
        ∀ j V, Entry_d M j V J → ∃ v, M.mem v V ∧ TableValue_d M C p j v := by
  have ram := raw_hom_finite_of_selective Z hw uf free select
  obtain_dep ⟨E,F,_,ff,total,valid⟩ := selective_slice_table Z hw uf ram tf pow prod fn bf bounded
  obtain_dep ⟨L,lf,cut⟩ := selective_cut_table Z hw uf ff total
  obtain_dep ⟨K,hK,diag⟩ := selective_diagonal Z hw uf free select lf
  obtain_dep ⟨H,hH,hHK,hHY⟩ := uf.1.2.2.2 K Y hK yU
  have inf : InfiniteReal_d M w H :=
    ⟨uf.1.1 H hH,fun j hj => free_member_cofinal Z hw uf free hH hj⟩
  obtain_dep ⟨e,seq⟩ := Characteristics.Cone.listing Z hw
    ((Characteristics.Cone.infinite Z hw).mpr inf)
  obtain_dep ⟨J,jf,menu⟩ := slalom_menu_table Z hw seq ff
    (fun A j K' v hit => (valid A j K' v hit).2.1) pow
  refine ⟨H,J,hH,hHY,jf,
    fun j V hj jV => slalom_menu_bound Z hw seq ff total hj (menu j V jV),?_⟩
  intro p ph pt j V jV
  have jw := jf.input_mem_of_pairMember jV
  obtain_dep ⟨x,jx,vLaw⟩ := menu j V jV
  have xH := seq.2.1.1.1.output_mem_of_pairMember jx
  have xw := seq.1.1 x xH
  have jx' := listing_index_lower Z hw seq j jw x jx
  obtainₛ A,aRaw := ⟪y ∈ p | y ∈ x ∨ y=x⟫
  have aLaw (y : M.Domain) : M.mem y A ↔ M.mem y p ∧ (M.mem y x ∨ y=x) := aRaw y
  have ap : M.MemberSubset A p := fun y hy => ((aLaw y).mp hy).1
  have aw : M.MemberSubset A w := fun y hy => inf.1 y (ph y (ap y hy))
  obtain_dep ⟨B,v,hB,hv,sel⟩ := total A j aw jw
  have good := (valid A j B v sel).2.2
  have through : ThroughCut_d M x A j :=
    ⟨fun y hy => ((aLaw y).mp hy).2,jx'⟩
  obtain_dep ⟨I,_,xI⟩ := lf.2.2 x xw
  have residual y (yp : M.mem y p) (ya : ¬ M.mem y A) : M.mem y B := by
    have yH := ph y yp
    have yw := inf.1 y yH
    have xy : M.mem x y := by
      rcases (hw.isOrdinal kp).compare_eq_l Z.1 yw xw with eq | yx | xy
      · exact (ya ((aLaw y).mpr ⟨yp,Or.inr eq⟩)).elim
      · exact (ya ((aLaw y).mpr ⟨yp,Or.inl yx⟩)).elim
      · exact xy
    exact cut x I xI A j B v through sel y
      (diag x (hHK x xH) y (hHK y yH) xy I xI)
  refine ⟨v,(vLaw v).mpr ⟨A,B,fun y hy =>
    ⟨ph y (ap y hy),((aLaw y).mp hy).2⟩,sel⟩,?_⟩
  exact good p (fun y hy => inf.1 y (ph y hy)) pt ap residual

#print axioms selective_base_slalom_native
end Formalizations.MeetingMADNegativeInner
