import CantorThickening

/-! Countable approximation and continuity from below for the completed measure algebra. -/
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

theoremₛ shrink_cover (hw : M.IsOmega w) (py : pow P w) (cl : Clopen_d M w P C)
    (op : ∀ Y, M.mem Y J → Open_d M w P Y ∧ ∃ X, M.mem X I ∧ Thick_d M U Y X)
    (cov : ∀ x, M.mem x C → ∃ Y, M.mem Y J ∧ M.mem x Y) :
    ∃ L, fin L ∧ M.MemberSubset L I ∧
      ∀ x, M.mem x C → ¬ M.mem x U → ∃ X, M.mem X L ∧ M.mem x X := by
  obtain_dep ⟨K,fk,kj,hit⟩ := compact_piece Z hw py cl (fun Y h => (op Y h).1) cov
  let ρ := (Definable.nilEnv U).push U
  let φ : BinarySchema 1 := {
    code := closedₛ thick_m (.bound 2) (.bound 1) .newest }
  have rel Y X : φ.denote ρ Y X ↔ Thick_d M U Y X :=
    readₛ thick_sat_l M ((ρ.push Y).push X)
      (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := K) (Y := I) (by
    intro Y hy
    obtain_dep ⟨X,hx,t⟩ := (op Y (kj Y hy)).2
    exact ⟨X,hx,(rel Y X).mpr t⟩)
  obtainₛ L,ran := ⟪ranₛ(F)⟫
  have map : M.IsSetFunctionFromTo pairs F K L := by
    refine ⟨fn.1,fn.2.1,?_⟩
    intro Y hy
    obtain_dep ⟨X,_,yx⟩ := fn.2.2 Y hy
    exact ⟨X,(ran X).mpr ⟨Y,yx⟩,yx⟩
  refine ⟨L,ZF.finite_image_l pairs zf hw fk map ?_,?_,?_⟩
  · intro X hx
    obtain_dep ⟨Y,yx⟩ := (ran X).mp hx
    exact ⟨Y,fn.input_mem_of_pairMember yx,yx⟩
  · intro X hx
    obtain_dep ⟨Y,yx⟩ := (ran X).mp hx
    exact fn.output_mem_of_pairMember yx
  intro x hx no
  obtain_dep ⟨Y,hy,xy⟩ := hit x hx
  obtain_dep ⟨X,hX,yx⟩ := map.2.2 Y hy
  exact ⟨X,hX,((((rel Y X).mp (pick Y X yx)) x).mp xy).resolve_right no⟩

/-- Approximation from below in a countable union. A finite subfamily
covers the whole union outside an exception of prescribed cost. -/
theoremₛ finite_approx (hw : M.IsOmega w) (py : pow P w)
    (count : card I w) (meas : ∀ X, M.mem X I → Meas_d pairs w P X)
    (un : M.IsUnionOf A I) (hi : M.mem i w) :
    ∃ W C L, Error_d pairs w P i W ∧ Clopen_d M w P C ∧ Outside_d M W A C ∧
      fin L ∧ M.MemberSubset L I ∧
      ∀ x, M.mem x A → ¬ M.mem x W → ∃ X, M.mem X L ∧ M.mem x X := by
  obtain_dep ⟨j,s,hj⟩ := hw.1.2 _ hi
  obtain_dep ⟨U,u,close⟩ := common_error Z hw py hj count meas
  obtain_dep ⟨J,B,op,ub,b,eq⟩ := thicken_all Z un u.1 close
  obtain_dep ⟨C,V,cl,sub,v,diff⟩ := open_piece Z hw py b hj
  obtain_dep ⟨W,e,uv⟩ := error_add Z hw py hj s.predecessor_mem u v
  obtain_dep ⟨L,fl,li,hit⟩ := shrink_cover Z hw py cl op (fun x h => (ub x).mp (sub x h))
  have yes x (n : ¬ M.mem x W) : M.mem x A ↔ M.mem x C := by
    apply (eq x (fun h => n ((uv x).mpr (.inl h)))).trans
    exact ⟨fun h => Classical.byContradiction
      (fun o => n ((uv x).mpr (.inr ((diff x).mpr ⟨h,o⟩)))),sub x⟩
  exact ⟨W,C,L,e,cl,yes,fl,li,fun x h n => hit x ((yes x n).mp h)
    (fun e => n ((uv x).mpr (.inl e)))⟩

theoremₛ meas_union (hw : M.IsOmega w) (py : pow P w)
    (count : card I w) (meas : ∀ X, M.mem X I → Meas_d pairs w P X)
    (un : M.IsUnionOf A I) : Meas_d pairs w P A := by
  constructor
  · intro x hx
    obtain_dep ⟨X,hX,e⟩ := (un x).mp hx
    exact (meas X hX).1 x e
  intro i hi
  obtain_dep ⟨W,C,_,e,cl,ok,_⟩ := finite_approx Z hw py count meas un hi
  exact ⟨W,C,e,cl,ok⟩

/-- Closedness of a dyadic outer bound along a countable union
whenever all finite subunions satisfy the same bound. -/
theoremₛ bound_union (hw : M.IsOmega w) (py : pow P w)
    (count : card I w) (meas : ∀ X, M.mem X I → Meas_d pairs w P X)
    (un : M.IsUnionOf A I)
    (bound : ∀ L, fin L → M.MemberSubset L I → ∀ B, M.IsUnionOf B L → Bound_d pairs w P k B) :
    Bound_d pairs w P k A := by
  intro i hi
  obtain_dep ⟨j,s,hj⟩ := hw.1.2 _ hi
  obtain_dep ⟨U,_,L,u,_,_,fl,li,hit⟩ := finite_approx Z hw py count meas un hj
  obtainₛ B,ub := ⟪⋃L⟫
  obtain_dep ⟨V,Y,v,y,g⟩ := bound L fl li B ub j hj
  obtain_dep ⟨W,e,uv⟩ := error_add Z hw py hj s.predecessor_mem u v
  refine ⟨W,Y,e,y,fun x h no => g x ((ub x).mpr (hit x h ?_)) ?_⟩
  · exact fun hu => no ((uv x).mpr (.inl hu))
  exact fun hv => no ((uv x).mpr (.inr hv))

theoremₛ meas_diff (hw : M.IsOmega w) (py : pow P w) (a : Meas_d pairs w P A)
    (b : Meas_d pairs w P B) (diff : ∀ x, M.mem x X ↔ M.mem x A ∧ ¬ M.mem x B) :
    Meas_d pairs w P X := by
  refine ⟨fun x h => a.1 x ((diff x).mp h).1,?_⟩
  intro i hi
  obtain_dep ⟨j,s,hj⟩ := hw.1.2 _ hi
  obtain_dep ⟨U,C,u,cl,ac⟩ := a.2 j hj
  obtain_dep ⟨V,D,v,dl,bd⟩ := b.2 j hj
  obtain_dep ⟨W,e,uv⟩ := error_add Z hw py hj s.predecessor_mem u v
  obtainₛ Y,cut := ⟪x ∈ C | x ∉ D⟫
  refine ⟨W,Y,e,clopen_diff Z hw cl dl cut,fun x n => (diff x).trans (Iff.trans ?_ (cut x).symm)⟩
  exact and_congr (ac x (fun h => n ((uv x).mpr (.inl h))))
    (not_congr (bd x (fun h => n ((uv x).mpr (.inr h)))))

end CantorMass
end InfinitaryCombinatorics.CountableSupport
