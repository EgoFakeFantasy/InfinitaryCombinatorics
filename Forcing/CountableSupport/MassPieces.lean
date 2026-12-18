import MassCancel

/-! Internal comparison after subdivision into pieces. -/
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

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Piece_d / piece_m (X Y H K i f) in M using J :=
  ⟪∃ A B, (∀ x, x ∈ A ↔ x ∈ X ∧ entry_sat_l(i,x,H)) ∧
    (∀ y, y ∈ B ↔ y ∈ Y ∧ entry_sat_l(i,y,K)) ∧ Formula.satisfies_isInjectionFromTo_iff(f,A,B)⟫

variable (M : Structure.{u}) in
set_predicate Sends_d / sends_m (I F x y) in M :=
  ⟪∃ i ∈ I, ∃ f, entry_sat_l(i,f,F) ∧ entry_sat_l(x,y,f)⟫

/-- Assemble internal injections on the pieces of a cover. Only the
target pieces must be disjoint. Each input gets one of its possible
images by internal choice. -/
theoremₛ pieces (cover : ∀ x, M.mem x X → ∃ i, M.mem i I ∧ Entry_d M i x H)
    (sep : ∀ i j y, M.mem i I → M.mem j I → M.mem y Y →
      Entry_d M i y K → Entry_d M j y K → i = j)
    (localSize : ∀ i, M.mem i I → ∀ A B,
      (∀ x, M.mem x A ↔ M.mem x X ∧ Entry_d M i x H) →
      (∀ y, M.mem y B ↔ M.mem y Y ∧ Entry_d M i y K) → card A B) :
    card X Y := by
  obtainₛ W,sq := ⟪X × Y⟫ using pairs
  obtainₛ P,pow := ⟪𝒫(W)⟫
  let ρ := ((((Definable.nilEnv X).push X).push Y).push H).push K
  let φ : BinarySchema 4 := {
    code := closedₛ piece_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i f : φ.denote ρ i f ↔ Piece_d pairs X Y H K i f :=
    readₛ piece_sat_l pairs Z.1 ((ρ.push i).push f)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := I) (Y := P) (by
    intro i hi
    obtainₛ A,ha := ⟪x ∈ X | entry_sat_l(i,x,H)⟫
    obtainₛ B,hb := ⟪y ∈ Y | entry_sat_l(i,y,K)⟫
    obtain_dep ⟨f,hf⟩ := localSize i hi A B ha hb
    refine ⟨f,(pow f).mpr ?_,(rel i f).mpr ⟨A,B,ha,hb,hf⟩⟩
    intro t ht
    obtain_dep ⟨x,y,xy⟩ := hf.1.1.1 t ht
    have e : Entry_d M x y f := ⟨t,xy,ht⟩
    exact (sq t).mpr ⟨x,((ha x).mp (hf.1.input_mem_of_pairMember e)).1,
      y,((hb y).mp (hf.1.output_mem_of_pairMember e)).1,xy⟩)
  let η := ((Definable.nilEnv X).push I).push F
  let ψ : BinarySchema 2 := {
    code := closedₛ sends_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have send x y : ψ.denote η x y ↔ Sends_d M I F x y :=
    readₛ sends_sat_l M Z.1 ((η.push x).push y)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,fg,hit⟩ := ZFC.uniformize_formula_l pairs Z ψ η (X := X) (Y := Y) (by
    intro x hx
    obtain_dep ⟨i,hi,ix⟩ := cover x hx
    obtain_dep ⟨f,_,if'⟩ := fn.2.2 i hi
    obtain_dep ⟨A,B,ha,hb,hf⟩ := (rel i f).mp (law i f if')
    obtain_dep ⟨y,hy,xy⟩ := hf.1.2.2 x ((ha x).mpr ⟨hx,ix⟩)
    exact ⟨y,((hb y).mp hy).1,(send x y).mpr ⟨i,hi,f,if',xy⟩⟩)
  refine ⟨g,fg,?_⟩
  intro x z y xy zy
  obtain_dep ⟨i,hi,f,if',e⟩ := (send x y).mp (hit x y xy)
  obtain_dep ⟨j,hj,h,jh,d⟩ := (send z y).mp (hit z y zy)
  obtain_dep ⟨A,B,_,hb,hf⟩ := (rel i f).mp (law i f if')
  obtain_dep ⟨C,D,_,hd,hh⟩ := (rel j h).mp (law j h jh)
  obtain ⟨hy,iy⟩ := (hb y).mp (hf.1.output_mem_of_pairMember e)
  have eq := sep i j y hi hj hy iy ((hd y).mp (hh.1.output_mem_of_pairMember d)).2
  subst j
  have same := fn.1.2 i f h if' jh
  subst h
  exact hf.2 x z y e d

end CantorMass
end InfinitaryCombinatorics.CountableSupport
