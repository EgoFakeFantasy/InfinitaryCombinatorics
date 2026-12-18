import PromiseSide

/-! Simultaneous compatibility with every new digit of a stronger stem. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Stem.Limit
open FilterZF
variable {w X N b B A T s t m p q f g i j a k n y v u r Y F G H J L U E P S : M.Domain}
variable {C R : BinarySchema 1}

private theoremₛ finite_stem (seq : Sequence pairs w t) : Finite_d pairs w t := by
  obtain_dep ⟨n,hn,fn⟩ := seq
  obtainₛ J,fj,law := ⟪v ∈ t ↦ i ∈ n | ∃ y, kpair_sat_l(v,i,y)⟫ using pairs
  case total => exact fn.1.1
  case unique =>
    rintro v _ i j ⟨_,iv⟩ ⟨_,jv⟩
    exact (kpair_injective_l M iv jv).1
  case bound =>
    rintro v i hv ⟨y,vy⟩
    exact fn.input_mem_of_pairMember (show Entry_d M i y t from ⟨v,vy,hv⟩)
  refine ⟨n,hn,J,fj,?_⟩
  intro v u i vi ui
  obtain_dep ⟨hv,x,vx⟩ := (law v i).mp vi
  obtain_dep ⟨hu,y,uy⟩ := (law u i).mp ui
  have eq := fn.1.2 i x y ⟨v,vx,hv⟩ ⟨u,uy,hu⟩
  subst y
  exact kpair_unique_l M Z.1 vx uy

variable (M : Structure.{u}) (R : BinarySchema 1) in
private set_predicate Clear_d / clear_m (w L z E) in M using R :=
  ⟪∀ a v, kpair_sat_l(z,a,v) → ∀ k ∈ E, ¬ Block_d(w,L,a,v,k)⟫

/-- Intersect the large sets over ranks and new stem entries. Only
the added digits are tested, so old violations are immaterial. -/
theoremₛ meet_set (hw : M.IsOmega w) (filter : Free pairs w U) (hm : M.mem m w)
    (seq : Sequence pairs w t)
    (guards : ∀ a, M.mem a m → ∃ g, M.mem g G ∧ Guards_d M R w L U a g)
    (legal : ∀ v, M.mem v t → M.mem v s ∨ ∀ g, M.mem g G → Admits (M := M) R w v g) :
    ∃ B, M.mem B U ∧ ∀ k, M.mem k B → ∀ v, M.mem v t → ¬ M.mem v s →
      ∀ a, M.mem a m → ¬ Block_d M R w L a v k := by
  obtainₛ D,diff := ⟪v ∈ t | v ∉ s⟫
  obtainₛ X,prod := ⟪m × D⟫ using pairs
  have fm : Finite_d pairs w m := ⟨m,hm,ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩
  have fd := ZF.finite_subset_l pairs zf (finite_stem Z seq)
    (show M.MemberSubset D t from fun v hv => ((diff v).mp hv).1)
  have fin := ZF.finite_product_l pairs zf hw fm fd prod
  let ρ := ((Definable.nilEnv w).push w).push L
  let φ : BinarySchema 2 := {
    code := closedₛ clear_m R (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel z E : φ.denote ρ z E ↔ Clear_d M R w L z E :=
    readₛ clear_sat_l M R Z.1 ((ρ.push z).push E)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨B,hb,all⟩ := common_set Z hw filter fin φ ρ (by
    intro z hz
    obtain_dep ⟨a,ha,v,hv,pr⟩ := (prod z).mp hz
    obtain_dep ⟨g,hg,guard⟩ := guards a ha
    obtain ⟨vt,vs⟩ := (diff v).mp hv
    obtain_dep ⟨l,hl,ft⟩ := seq
    obtain_dep ⟨i,y,pair⟩ := ft.1.1 v vt
    have edge : Entry_d M i y t := ⟨v,pair,vt⟩
    have hi := (hw.isOrdinal kp).transitive l hl i (ft.input_mem_of_pairMember edge)
    obtain_dep ⟨E,he,test⟩ := complement Z filter
      (guard i hi y (ft.output_mem_of_pairMember edge) v pair ((legal v vt).resolve_left vs g hg))
    refine ⟨E,he,(rel z E).mpr ?_⟩
    intro c x other
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pr other
    exact test)
  refine ⟨B,hb,fun k hk v vt vs a ha => ?_⟩
  obtain_dep ⟨z,pr⟩ := (pairs).total a v
  obtain_dep ⟨E,test,ke⟩ := all k hk z ((prod z).mpr ⟨a,ha,v,(diff v).mpr ⟨vt,vs⟩,pr⟩)
  exact (rel z E).mp test a v pr k ke

theoremₛ meet (hw : M.IsOmega w) (filter : Free pairs w U) (hm : M.mem m w)
    (seq : Sequence pairs w t)
    (guards : ∀ a, M.mem a m → ∃ g, M.mem g G ∧ Guards_d M R w L U a g)
    (legal : ∀ v, M.mem v t → M.mem v s ∨ ∀ g, M.mem g G → Admits (M := M) R w v g)
    (hn : M.mem n w) :
    ∃ k, M.mem k w ∧ M.mem n k ∧ ∀ v, M.mem v t → ¬ M.mem v s →
      ∀ a, M.mem a m → ¬ Block_d M R w L a v k := by
  obtain_dep ⟨B,hb,all⟩ := meet_set Z hw filter hm seq guards legal
  obtain_dep ⟨k,hk,nk,kb⟩ := late Z hw filter hb hn
  exact ⟨k,hk,nk,all k kb⟩

end Stem.Limit


end InfinitaryCombinatorics.CountableSupport
