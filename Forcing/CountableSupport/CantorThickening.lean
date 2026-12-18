import CantorMeasurable

/-! Simultaneous approximation of a countable family outside one open exception. -/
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

variable (L : kpair_convention_l.Interpretation M) in
set_predicate Pad_d / pad_m (w P J X U) in M using L :=
  ⟪(∃ C, clopen_sat_l(w,P,C) ∧ outside_sat_l(U,X,C)) ∧
    ∀ i l, entry_sat_l(X,i,J) → Formula.satisfies_isSuccessor_iff(l,i) →
      error_sat_l(w,P,l,U)⟫

/-- Use disjoint positions of one geometric series to spend an
arbitrarily small total error on all members of a countable family. -/
theoremₛ common_error (hw : M.IsOmega w) (py : pow P w) (hk : M.mem k w)
    (count : card I w) (meas : ∀ X, M.mem X I → Meas_d pairs w P X) :
    ∃ U, Error_d pairs w P k U ∧ ∀ X, M.mem X I →
      ∃ C, Clopen_d M w P C ∧ Outside_d M U X C := by
  obtain_dep ⟨J,inj,late⟩ := tail_index Z hw hk count
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  let ρ := (((Definable.nilEnv w).push w).push P).push J
  let φ : BinarySchema 3 := {
    code := closedₛ pad_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel X U : φ.denote ρ X U ↔ Pad_d pairs w P J X U :=
    readₛ pad_sat_l pairs Z.1 ((ρ.push X).push U)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨G,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := I) (Y := Q) (by
    intro X hx
    obtain_dep ⟨i,hi,xi⟩ := inj.1.2.2 X hx
    obtain_dep ⟨l,s,hl⟩ := hw.1.2 i hi
    obtain_dep ⟨U,C,e,cl,ok⟩ := (meas X hx).2 l hl
    refine ⟨U,(pq U).mpr e.1.1,(rel X U).mpr ⟨⟨C,cl,ok⟩,?_⟩⟩
    intro j m xj t
    have eq := inj.1.1.2 X i j xi xj
    subst j
    exact s.eq Z.1 t ▸ e)
  have get {X V i} (xi : ent X i J) (xu : ent X V G) (hi : M.mem i w) :
      Open_d M w P V := by
    obtain_dep ⟨l,s,_⟩ := hw.1.2 i hi
    exact (((rel X V).mp (law X V xu)).2 i l xi s).1
  obtainₛ W,un := ⟪w ∪ Q⟫
  obtainₛ F,graph,edge := ⟪i,U ∈ W | ∃ X, entry_sat_l(X,i,J) ∧ entry_sat_l(X,U,G)⟫ using pairs
  have series : Series pairs w P F := by
    constructor
    · intro i X Y _ ix iy
      obtain_dep ⟨_,_,A,ai,ax⟩ := (edge i X).mp ix
      obtain_dep ⟨_,_,B,bi,by'⟩ := (edge i Y).mp iy
      have eq := inj.2 A B i ai bi
      subst B
      exact fn.1.2 A X Y ax by'
    · intro i V hi iv
      obtain_dep ⟨_,_,X,xi,xv⟩ := (edge i V).mp iv
      exact get xi xv hi
    intro i l V _ s _ iv
    obtain_dep ⟨_,_,X,xi,xv⟩ := (edge i V).mp iv
    exact (((rel X V).mp (law X V xv)).2 i l xi s).2
  obtain_dep ⟨U,op,lt,tail⟩ := small_tail Z hw py series hk
  refine ⟨U,⟨op,lt⟩,?_⟩
  intro X hx
  obtain_dep ⟨i,hi,xi⟩ := inj.1.2.2 X hx
  obtain_dep ⟨V,hv,xv⟩ := fn.2.2 X hx
  obtain_dep ⟨C,cl,ok⟩ := ((rel X V).mp (law X V xv)).1
  refine ⟨C,cl,fun x no => ok x (fun h => no ((tail x).mpr ?_))⟩
  exact ⟨i,hi,late X i xi,V,(edge i V).mpr
    ⟨(un i).mpr (.inl hi),(un V).mpr (.inr hv),X,xi,xv⟩,h⟩

variable (M : Structure.{u}) in
set_predicate Thick_d / thick_m (U Y X) in M :=
  ⟪∀ x, x ∈ Y ↔ x ∈ X ∨ x ∈ U⟫

theoremₛ thicken (u : Open_d M w P U) (cl : Clopen_d M w P C)
    (ok : Outside_d M U X C) (cut : Thick_d M U Y X) : Open_d M w P Y := by
  refine open_union (open_of_clopen cl) u ?_
  intro x
  by_cases h : M.mem x U
  · exact iff_of_true ((cut x).mpr (.inr h)) (.inr h)
  exact (cut x).trans (or_congr (ok x h) Iff.rfl)

include Z in
/-- The family of open supersets obtained with the same exception
has a union differing from the original union only there. -/
theoremₛ thicken_all (un : M.IsUnionOf A I) (u : Open_d M w P U)
    (close : ∀ X, M.mem X I → ∃ C, Clopen_d M w P C ∧ Outside_d M U X C) :
    ∃ J B, (∀ Y, M.mem Y J → Open_d M w P Y ∧ ∃ X, M.mem X I ∧ Thick_d M U Y X) ∧
      M.IsUnionOf B J ∧ Open_d M w P B ∧ Outside_d M U A B := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ J,cut := ⟪Y ∈ Q | ∃ X ∈ I, thick_sat_l(U,Y,X)⟫
  have op Y (hy : M.mem Y J) : Open_d M w P Y ∧ ∃ X, M.mem X I ∧ Thick_d M U Y X := by
    obtain_dep ⟨_,X,hx,t⟩ := (cut Y).mp hy
    obtain_dep ⟨C,cl,ok⟩ := close X hx
    exact ⟨thicken u cl ok t,X,hx,t⟩
  obtainₛ B,ub := ⟪⋃J⟫
  refine ⟨J,B,op,ub,⟨?_,?_⟩,?_⟩
  · intro x hx
    obtain_dep ⟨Y,hy,h⟩ := (ub x).mp hx
    exact (op Y hy).1.1 x h
  · intro x hx
    obtain_dep ⟨Y,hy,h⟩ := (ub x).mp hx
    obtain_dep ⟨m,hm,d⟩ := (op Y hy).1.2 x h
    exact ⟨m,hm,fun y e a => (ub y).mpr ⟨Y,hy,d y e a⟩⟩
  intro x no
  constructor
  · intro hx
    obtain_dep ⟨X,hX,e⟩ := (un x).mp hx
    obtainₛ Y,t := ⟪X ∪ U⟫
    obtain_dep ⟨C,cl,ok⟩ := close X hX
    exact (ub x).mpr ⟨Y,(cut Y).mpr ⟨(pq Y).mpr (thicken u cl ok t).1,X,hX,t⟩,(t x).mpr (.inl e)⟩
  intro hx
  obtain_dep ⟨Y,hy,h⟩ := (ub x).mp hx
  obtain_dep ⟨X,hX,t⟩ := (op Y hy).2
  exact (un x).mpr ⟨X,hX,((t x).mp h).resolve_right no⟩

end CantorMass
end InfinitaryCombinatorics.CountableSupport
