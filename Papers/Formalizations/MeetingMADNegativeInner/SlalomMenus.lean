import Formalizations.MeetingMADNegativeInner.SlalomCuts
import DenseCone
import YesMetaZFC.SetTheory.Card.PowerBound

/-! Actual increasing enumeration, prefix counting and the finite
slalom menus. The width is represented by the real internal power set
of the successor index, so no external cardinal arithmetic is used. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable (M : Structure.{u}) in
set_predicate IndexLower_d / indexLower_m (e j) in M :=
  ⟪∀ x, entry_sat_l(j,x,e) → j ∈ x ∨ Formula.satisfies_extensionalEq_iff_eq(j,x)⟫

variable (M : Structure.{u}) in
set_predicate MenuValue_d / menuValue_m (F H x j v) in M :=
  ⟪∃ A K, (∀ a ∈ A, a ∈ H ∧ (a ∈ x ∨ Formula.satisfies_extensionalEq_iff_eq(a,x))) ∧
    SelectedSlice_d(F,A,j,K,v)⟫

variable (M : Structure.{u}) in
set_predicate MenuAt_d / menuAt_m (F H e j V) in M :=
  ⟪∃ x, entry_sat_l(j,x,e) ∧ ∀ v, v ∈ V ↔ MenuValue_d(F,H,x,j,v)⟫

variable {w U H e D E F : M.Domain}

/-- An internal increasing enumeration dominates the identity on its
own omega, by actual definable induction. -/
theoremₛ listing_index_lower (hw : M.IsOmega w)
    (seq : Characteristics.Cone.Listing pairs w H e) :
    ∀ j, M.mem j w → IndexLower_d M e j := by
  have ord := hw.isOrdinal kp
  have fn := seq.2.1.1.1
  apply hw.induction (fun j => IndexLower_d M e j)
  · obtainₛ B,law := ⟪j ∈ w | IndexLower_d(e,j)⟫
    exact ⟨B,law⟩
  · intro o empty x ox
    have ow := fn.input_mem_of_pairMember ox
    have xw := seq.1.1 x (fn.output_mem_of_pairMember ox)
    rcases ord.compare_eq_l Z.1 ow xw with eq | lt | gt
    · exact Or.inr eq
    · exact Or.inl lt
    · exact (empty x gt).elim
  · intro n hn ih s hs y sy
    obtain_dep ⟨x,hx,nx⟩ := fn.2.2 n hn
    have yw := seq.1.1 y (fn.output_mem_of_pairMember sy)
    have sw := fn.input_mem_of_pairMember sy
    have xy := seq.2.2 n s x y hs.predecessor_mem nx sy
    have ny : M.mem n y := (ih x nx).elim
      ((ord.mem yw).transitive x xy n) (fun e => e.symm ▸ xy)
    rcases ord.compare_eq_l Z.1 sw yw with eq | lt | gt
    · exact Or.inr eq
    · exact Or.inl lt
    · rcases (hs y).mp gt with yn | eq
      · exact (KP.mem_irrefl_d kp n ((ord.mem hn).transitive y yn n ny)).elim
      · exact (KP.mem_irrefl_d kp n (Z.1.eq_of_same_members y n eq ▸ ny)).elim

/-- A prefix ending at the j-th member of an actual increasing listing
injects into the successor of j. -/
theoremₛ listing_prefix_injection (hw : M.IsOmega w)
    (seq : Characteristics.Cone.Listing pairs w H e) {j x s Q}
    (jx : Entry_d M j x e) (hs : M.SuccessorOf s j)
    (qLaw : ∀ y, M.mem y Q ↔ M.mem y H ∧ (M.mem y x ∨ y=x)) :
    M.CardinalLessOrEqual pairs Q s := by
  have fn := seq.2.1.1.1
  have ord := hw.isOrdinal kp
  have jw := fn.input_mem_of_pairMember jx
  have xw := seq.1.1 x (fn.output_mem_of_pairMember jx)
  have bound y i (yq : M.mem y Q) (iy : Entry_d M i y e) : M.mem i s := by
    have iw := fn.input_mem_of_pairMember iy
    have yw := seq.1.1 y ((qLaw y).mp yq).1
    rcases ord.compare_eq_l Z.1 iw jw with eq | lt | gt
    · exact eq.symm ▸ hs.predecessor_mem
    · exact (hs i).mpr (Or.inl lt)
    · have xy := seq.2.2 j i x y gt jx iy
      rcases ((qLaw y).mp yq).2 with yx | eq
      · exact (KP.mem_irrefl_d kp y ((ord.mem yw).transitive x xy y yx)).elim
      · exact (KP.mem_irrefl_d kp x (eq ▸ xy)).elim
  obtainₛ G,gf,law := ⟪y ∈ Q ↦ i ∈ s | entry_sat_l(i,y,e)⟫ using pairs
  case total =>
    intro y hy
    obtain_dep ⟨i,_,iy⟩ := seq.2.1.2 y ((qLaw y).mp hy).1
    exact ⟨i,iy⟩
  case unique =>
    intro y _ i k iy ky
    exact seq.2.1.1.2 i k y iy ky
  refine ⟨G,gf,?_⟩
  intro y z i yi zi
  exact fn.1.2 i y z ((law y i).mp yi).2 ((law z i).mp zi).2

/-- A finite menu is a genuine image of the prefix powerset. Its
cardinality is bounded by the powerset of the successor of j. -/
theoremₛ slalom_menu_bound (hw : M.IsOmega w)
    (seq : Characteristics.Cone.Listing pairs w H e)
    (ff : M.IsSetFunctionFromTo pairs F D E)
    (total : ∀ A j, M.MemberSubset A w → M.mem j w →
      ∃ K v, M.mem K U ∧ M.mem v w ∧ SelectedSlice_d M F A j K v)
    {j V} (hj : M.mem j w) (menu : MenuAt_d M F H e j V) :
    ∃ s B, M.SuccessorOf s j ∧ M.IsPowerSetOf B s ∧ M.CardinalLessOrEqual pairs V B := by
  obtain_dep ⟨x,jx,vLaw⟩ := menu
  obtain_dep ⟨s,hs,hsw⟩ := hw.1.2 j hj
  obtainₛ Q,qRaw := ⟪y ∈ H | y ∈ x ∨ y=x⟫
  have qLaw (y : M.Domain) : M.mem y Q ↔ M.mem y H ∧ (M.mem y x ∨ y=x) := qRaw y
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf Q
  obtain_dep ⟨B,bpow⟩ := ZF.exists_powerSet zf s
  obtain_dep ⟨G,inj⟩ := listing_prefix_injection Z hw seq jx hs qLaw
  have powerBound := ZF.power_injection_l pairs zf pow bpow inj
  obtainₛ J,jf,edge := ⟪A ∈ P ↦ v ∈ V | ∃ K, SelectedSlice_d(F,A,j,K,v)⟫ using pairs
  case total =>
    intro A hA
    obtain_dep ⟨K,v,_,_,sel⟩ := total A j
      (fun y hy => seq.1.1 y ((qLaw y).mp ((pow A).mp hA y hy)).1) hj
    exact ⟨v,K,sel⟩
  case unique =>
    intro A _ v v' ⟨K,sel⟩ ⟨K',sel'⟩
    exact (selected_slice_unique Z ff sel sel').2
  case bound =>
    intro A v hA sel
    obtain_dep ⟨K,hit⟩ := sel
    exact (vLaw v).mpr ⟨A,K,fun y hy => (qLaw y).mp ((pow A).mp hA y hy),hit⟩
  have onto : M.IsSetSurjectiveOnto pairs J P V := by
    intro v hv
    obtain_dep ⟨A,K,aQ,sel⟩ := (vLaw v).mp hv
    exact ⟨A,(pow A).mpr (fun y hy => (qLaw y).mpr (aQ y hy)),
      (edge A v).mpr ⟨(pow A).mpr (fun y hy => (qLaw y).mpr (aQ y hy)),K,sel⟩⟩
  obtain_dep ⟨I,hi⟩ := ZFC.surjection_bound_l pairs Z jf onto
  obtain_dep ⟨L,hl⟩ := powerBound
  exact ⟨s,B,hs,bpow,ZF.exists_compositionInjection zf pairs hi hl⟩

/-- All menus are read from the single selected-slice table; they are
actual sets and an actual countable internal function. -/
theoremₛ slalom_menu_table (hw : M.IsOmega w)
    (seq : Characteristics.Cone.Listing pairs w H e)
    (ff : M.IsSetFunctionFromTo pairs F D E)
    (valid : ∀ A j K v, SelectedSlice_d M F A j K v → M.mem v w)
    {P} (pow : M.IsPowerSetOf P w) :
    ∃ J, M.IsSetFunctionFromTo pairs J w P ∧
      ∀ j V, Entry_d M j V J → MenuAt_d M F H e j V := by
  let ρ := (((Definable.nilEnv F).push F).push H).push e
  let φ : BinarySchema 3 := {code := closedₛ menuAt_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read j V : φ.denote ρ j V ↔ MenuAt_d M F H e j V :=
    readₛ menuAt_sat_l M Z.1 ((ρ.push j).push V) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨J,jf,choose⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := P) (by
    intro j hj
    obtain_dep ⟨x,hx,jx⟩ := seq.2.1.1.1.2.2 j hj
    obtainₛ V,vLaw := ⟪v ∈ w | MenuValue_d(F,H,x,j,v)⟫
    have eq v : M.mem v V ↔ MenuValue_d M F H x j v := by
      refine (vLaw v).trans ⟨And.right,?_⟩
      intro h
      obtain_dep ⟨A,K,aQ,sel⟩ := h
      exact ⟨valid A j K v sel,A,K,aQ,sel⟩
    exact ⟨V,(pow V).mpr (fun v hv => ((vLaw v).mp hv).1),(read j V).mpr ⟨x,jx,eq⟩⟩)
  exact ⟨J,jf,fun j V jV => (read j V).mp (choose j V jV)⟩

#print axioms listing_index_lower
#print axioms listing_prefix_injection
#print axioms slalom_menu_bound
#print axioms slalom_menu_table
end Formalizations.MeetingMADNegativeInner
