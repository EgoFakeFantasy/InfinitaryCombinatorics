import CantorConvergence

/-! Arbitrary suprema modulo null sets with a countable subfamily as witness. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

/-- Countable unions are actual representatives of the supremum
modulo null sets. No measurability of the upper bound is required. -/
theoremₛ almost_union (hw : M.IsOmega w) (py : pow P w) (count : card I w)
    (sub : ∀ X, M.mem X I → M.MemberSubset X P) (un : M.IsUnionOf A I)
    (upper : ∀ X, M.mem X I → Almost_d pairs w P X B) :
    Almost_d pairs w P A B := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ f,fn,read := ⟪X ∈ I ↦ Y ∈ Q | ∀ x, x ∈ Y ↔ x ∈ X ∧ x ∉ B⟫ using pairs
  case total =>
    intro X _
    obtainₛ Y,cut := ⟪x ∈ X | x ∉ B⟫
    exact ⟨Y,cut⟩
  case unique => exact fun _ _ V W v u => Z.1.eq_of_same_members V W fun x => (v x).trans (u x).symm
  case bound => exact fun X Y hx h => (pq Y).mpr fun x xy => sub X hx x ((h x).mp xy).1
  obtainₛ L,ran := ⟪ranₛ(f)⟫
  obtainₛ D,diff := ⟪x ∈ A | x ∉ B⟫
  apply (almost_null Z _ diff).mpr
  · apply countable_union Z hw py (small_range Z (hw.isOrdinal kp) count fn.1 fn.2.1 ran)
    · intro Y hy
      obtain_dep ⟨X,xy⟩ := (ran Y).mp hy
      obtain ⟨hx,h⟩ := (read X Y).mp xy
      exact (almost_null Z (sub X hx) h).mp (upper X hx)
    intro x h
    obtain ⟨xa,no⟩ := (diff x).mp h
    obtain_dep ⟨X,hx,e⟩ := (un x).mp xa
    obtain_dep ⟨Y,_,xy⟩ := fn.2.2 X hx
    exact ⟨Y,(ran Y).mpr ⟨X,xy⟩,(((read X Y).mp xy).2 x).mpr ⟨e,no⟩⟩
  intro x h
  obtain_dep ⟨X,hx,e⟩ := (un x).mp h
  exact sub X hx x e

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Sample_d / sample_m (w P t X) in M using J :=
  ⟪∃ i C U, kpair_sat_l(t,i,C) ∧ error_sat_l(w,P,i,U) ∧ outside_sat_l(U,X,C)⟫

/-- Choose one set per occupied clopen ball. Their union contains
each member of the original, possibly uncountable family modulo null. -/
theoremₛ samples (hw : M.IsOmega w) (py : pow P w)
    (meas : ∀ X, M.mem X I → Meas_d pairs w P X) :
    ∃ L, card L w ∧ M.MemberSubset L I ∧
      ∀ A, M.IsUnionOf A L → ∀ X, M.mem X I → Almost_d pairs w P X A := by
  obtain_dep ⟨B,book'⟩ := book Z w P
  obtainₛ W,rect := ⟪w × B⟫ using pairs
  have small := ZF.countable_product_l pairs zf hw (refl Z w) (countable_book Z hw py book') rect
  obtainₛ J,cut := ⟪t ∈ W | ∃ X ∈ I, sample_sat_l(w,P,t,X)⟫ using pairs
  have count := trans Z (inc Z (fun t h => ((cut t).mp h).1)) small
  let ρ := ((Definable.nilEnv w).push w).push P
  let φ : BinarySchema 2 := {
    code := closedₛ sample_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel t X : φ.denote ρ t X ↔ Sample_d pairs w P t X :=
    readₛ sample_sat_l pairs Z.1 ((ρ.push t).push X)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := J) (Y := I) (by
    intro t ht
    obtain_dep ⟨_,X,hx,s⟩ := (cut t).mp ht
    exact ⟨X,hx,(rel t X).mpr s⟩)
  obtainₛ L,ran := ⟪ranₛ(f)⟫
  refine ⟨L,small_range Z (hw.isOrdinal kp) count fn.1 fn.2.1 ran,?_,?_⟩
  · intro X h
    obtain_dep ⟨t,e⟩ := (ran X).mp h
    exact fn.output_mem_of_pairMember e
  intro A un X hx i hi
  obtain_dep ⟨j,s,hj⟩ := hw.1.2 _ hi
  obtain_dep ⟨U,C,u,cl,ok⟩ := (meas X hx).2 j hj
  obtain_dep ⟨t,key⟩ := pairs.total j C
  have ht := (cut t).mpr ⟨(rect t).mpr ⟨j,hj,C,(book' C).mpr cl,key⟩,
    X,hx,j,C,U,key,u,ok⟩
  obtain_dep ⟨Y,_,ty⟩ := fn.2.2 t ht
  obtain_dep ⟨l,D,V,key',v,ok'⟩ := (rel t Y).mp (pick t Y ty)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key key'
  obtain_dep ⟨E,e,uv⟩ := error_add Z hw py hj s.predecessor_mem u v
  refine ⟨E,e,?_⟩
  intro x h no
  apply Classical.byContradiction
  intro out
  have inC := (ok x (fun h => out ((uv x).mpr (.inl h)))).mp h
  have inY := (ok' x (fun h => out ((uv x).mpr (.inr h)))).mpr inC
  exact no ((un x).mpr ⟨Y,(ran Y).mpr ⟨t,ty⟩,inY⟩)

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Sup_d / sup_m (w P I A) in M using J :=
  ⟪meas_sat_l(w,P,A) ∧ (∀ X ∈ I, almost_sat_l(w,P,X,A)) ∧
    ∃ L, Formula.satisfies_cardinalLessOrEqual_iff(L,w) ∧ L ⊆ I ∧
      Formula.satisfies_isUnion_iff(A,L)⟫

theoremₛ supremum (hw : M.IsOmega w) (py : pow P w)
    (meas : ∀ X, M.mem X I → Meas_d pairs w P X) :
    ∃ A, Sup_d pairs w P I A := by
  obtain_dep ⟨L,count,sub,hit⟩ := samples Z hw py meas
  obtainₛ A,un := ⟪⋃L⟫
  exact ⟨A,meas_union Z hw py count (fun X h => meas X (sub X h)) un,
    hit A un,L,count,sub,un⟩

theoremₛ sup_le (hw : M.IsOmega w) (py : pow P w)
    (sub : ∀ X, M.mem X I → M.MemberSubset X P) (sup : Sup_d pairs w P I A)
    (upper : ∀ X, M.mem X I → Almost_d pairs w P X B) : Almost_d pairs w P A B := by
  obtain_dep ⟨L,count,li,un⟩ := sup.2.2
  exact almost_union Z hw py count (fun X h => sub X (li X h)) un (fun X h => upper X (li X h))

theoremₛ sup_bound (hw : M.IsOmega w) (py : pow P w)
    (meas : ∀ X, M.mem X I → Meas_d pairs w P X) (sup : Sup_d pairs w P I A)
    (bound : ∀ L, fin L → M.MemberSubset L I → ∀ B, M.IsUnionOf B L → Bound_d pairs w P k B) :
    Bound_d pairs w P k A := by
  obtain_dep ⟨L,count,li,un⟩ := sup.2.2
  exact bound_union Z hw py count (fun X h => meas X (li X h)) un
    (fun J fj jl => bound J fj fun X h => li X (jl X h))

end CantorMass
end InfinitaryCombinatorics.CountableSupport
