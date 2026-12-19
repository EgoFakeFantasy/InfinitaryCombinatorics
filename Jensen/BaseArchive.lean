import BaseCompact

/-! # A set of ordered levels

For a fixed top carrier collect the data of every earlier level into
one graph, including the row for the top. The argument uses internal
Collection and uniqueness of the entire row, including both stocks. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q o G H J K O S γ δ η ξ i' x' y' k' a' b' c' d' p' q' r' s' t' z' w' m' v' G' : M.Domain}
open YesMetaZFC.SetTheory.Internal

variable {Z : M.Models ZF} {D₀ : Nat}

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Node_d / node_m (ω T U L B W E) in M using I :=
  ⟪(Same_d(U,T) ∨ U ∈ T) ∧ (∃ γ, Layer_d(ω,γ,U,L)) ∧ Base_d(ω,U,B) ∧
    Priority_d(L,E,W) ∧ Agenda_d(ω,U,L,E)⟫

set_predicate RowValue_d / rowValue_m (ω T U v) in M using I :=
  ⟪∃ L B W E w, Node_d(ω,T,U,L,B,W,E) ∧ kpair_sat_l(v,L,w) ∧ Rd_triple_d(w,B,W,E)⟫

end

theoremₛ Node_d.unique (h : Node_d (pairs Z) ω T U L B W E) (hw : M.IsOmega ω)
    (g : Node_d (pairs Z) ω T U N D R F) : L = N ∧ B = D ∧ W = R ∧ E = F := by
  obtain ⟨_,⟨_,l⟩,b,w,e⟩ := h
  obtain ⟨_,⟨_,r⟩,d,v,f⟩ := g
  obtain rfl := (l.same r hw).2
  obtain rfl := e.unique f
  exact ⟨rfl,b.unique d,w.unique Z v,rfl⟩

theoremₛ RowValue_d.unique (h : RowValue_d (pairs Z) ω T U v) (hw : M.IsOmega ω)
    (g : RowValue_d (pairs Z) ω T U v') : v = v' := by
  obtain ⟨_,_,_,_,_,l,k,t⟩ := h
  obtain ⟨_,_,_,_,_,l',k',t'⟩ := g
  obtain ⟨rfl,rfl,rfl,rfl⟩ := l.unique hw l'
  obtain rfl := pn_triple_unique_l Z.1 t t'
  exact kpair_unique_l M Z.1 k k'

structure Archive (Z : M.Models ZF) (ω T A : M.Domain) : Prop where
  hw : M.IsOmega ω
  tr : M.TransitiveSet T
  read : ∀ {U L B W E}, Level_d A U L B W E ↔ Node_d (pairs Z) ω T U L B W E

theoremₛ archive_ex (l : Layer_d (pairs Z) ω γ T L) (hw : M.IsOmega ω) :
    ∃ A, Archive Z ω T A := by
  let I := pairs Z
  obtainₛ S, add := ⟪T ∪ {T}⟫
  obtainₛ D, dom := ⟪U ∈ S | ∃ v, RowValue_d(ω,T,U,v)⟫ using I
  let ρ : Env M 2 := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push T
  let φ : BinarySchema 2 := {
    code := closedₛ rowValue_m
      (.bound 3) (.bound 2) (.bound 1) .newest}
  have read U v : φ.denote ρ U v ↔ RowValue_d (pairs Z) ω T U v :=
    readₛ rowValue_sat_l (pairs Z) Z.1 ..
  obtain ⟨Q,c⟩ := ZF.collection_exists_d Z φ ρ D (fun U m => by
    obtain ⟨_,v,h⟩ := (dom U).mp m
    exact ⟨v,(read _ _).mpr h⟩)
  obtainₛ A, fn, a := ⟪U ∈ D ↦ v ∈ Q | RowValue_d(ω,T,U,v)⟫ using I
  case unique => exact fun _ _ _ _ g f => g.unique hw f
  case bound =>
    intro U v m g
    obtain ⟨v',k,r⟩ := c _ m
    obtain rfl := g.unique hw ((read _ _).mp r)
    exact k
  refine ⟨A,hw,l.tr hw,?_⟩
  intro U L B W E
  constructor
  · rintro ⟨v,w,e,k,t⟩
    obtain ⟨_,_,_,_,_,_,g,k',t'⟩ := (a U v).mp e
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M k k'
    obtain ⟨rfl,rfl,rfl⟩ := pc_triple_inj_l t t'
    exact g
  intro g
  obtain ⟨w,t⟩ := triple_ex Z B W E
  obtain ⟨v,k⟩ := I.total L w
  have r : RowValue_d I ω T U v := ⟨L,B,W,E,w,g,k,t⟩
  exact ⟨v,w,(a _ _).mpr ⟨(dom _).mpr ⟨(add _).mpr g.1.symm,v,r⟩,r⟩,k,t⟩

theoremₛ Archive.row (a : Archive Z ω T A) (l : Layer_d (pairs Z) ω γ U L)
    (bound : U = T ∨ M.mem U T) : ∃ B W E, Level_d A U L B W E := by
  obtain ⟨B,b⟩ := l.base a.hw
  obtain ⟨E,e⟩ := agenda_ex Z ω U L
  obtain ⟨W,w⟩ := priority_ex Z L E
  exact ⟨B,W,E,a.read.mpr ⟨bound,⟨_,l⟩,b,w,e⟩⟩

theoremₛ Archive.earlier (a : Archive Z ω T A) (g : Level_d A U L B W E)
    (v : Layer_d (pairs Z) ω δ V N) (vu : V = U ∨ M.mem V U) :
    ∃ D R F, Level_d A V N D R F := by
  apply a.row v
  have p := (a.read.mp g).1
  rcases vu with rfl|m
  · exact p
  rcases p with rfl|k
  · exact .inr m
  exact .inr (a.tr _ k _ m)

end InfinitaryCombinatorics.Jensen.Fine
