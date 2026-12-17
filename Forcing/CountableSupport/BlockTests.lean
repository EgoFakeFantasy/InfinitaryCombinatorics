import FrechetPreservation
import YesMetaZFC.SetTheory.Card.CountableUnion

/-! A uniform interval test for strong splitting families inside a ZFC model. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BlockSplitting
variable {w X N b B R D V J F K H G L i y x n j a f g z h k m c Y S P A δ γ α : M.Domain}

section
variable (M : Structure.{u})

/-- The empty index selects membership and a nonempty index selects
nonmembership. Using indices in ω lets one quantify both cases internally. -/
set_predicate Color_d / color_m (c x a) in M :=
  ⟪Formula.satisfies_isEmpty_iff(c) ↔ a ∈ x⟫

/-- The chosen colour occurs in the open interval (i,j). -/
set_predicate Hits_d / hits_m (c x i j) in M :=
  ⟪∃ a ∈ j, i ∈ a ∧ Color_d(c,x,a)⟫

set_predicate Uniform_d / uniform_m (c Y i j) in M :=
  ⟪∀ x ∈ Y, Hits_d(c,x,i,j)⟫

/-- Every sufficiently long initial part of the tail after i meets
the indicated colour of all members of Y, with one endpoint for Y. -/
set_predicate Defect_d / defect_m (w c Y) in M :=
  ⟪∀ i ∈ w, ∃ j ∈ w, Uniform_d(c,Y,i,j)⟫

end

variable (I : kpair_convention_l.Interpretation M) in
/-- Every subfamily with such uniform bounds is countable. Membership
in the power set of ω and uncountability are kept separately. -/
set_predicate Thin_d / thin_m (w X) in M using I :=
  ⟪∀ c ∈ w, ∀ Y, Y ⊆ X → defect_sat_l(w,c,Y) → Formula.satisfies_cardinalLessOrEqual_iff(Y,w)⟫

theoremₛ endpoints (bad : Defect_d M w c Y) :
    ∃ f, M.IsSetFunctionFromTo pairs f w w ∧
      ∀ i j, Entry_d M i j f → Uniform_d M c Y i j := by
  let ρ := ((Definable.nilEnv w).push c).push Y
  let φ : BinarySchema 2 := {
    code := closedₛ uniform_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i j : φ.denote ρ i j ↔ Uniform_d M c Y i j :=
    readₛ uniform_sat_l M ((ρ.push i).push j)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro i hi
    obtain_dep ⟨j,hj,test⟩ := bad i hi
    exact ⟨j,hj,(rel i j).mpr test⟩)
  exact ⟨f,fn,fun i j ij => (rel i j).mp (law i j ij)⟩

theoremₛ small_subset (sub : M.MemberSubset Y X) (small : M.CardinalLessOrEqual pairs X w) :
    M.CardinalLessOrEqual pairs Y w := by
  obtain_dep ⟨i,hi⟩ := ZF.exists_inclusionInjection zf pairs sub
  obtain_dep ⟨j,hj⟩ := small
  exact ZF.exists_compositionInjection zf pairs hi hj

/-- A countably indexed cover by countable sets gives a countable
union, with no external enumeration of the index set. -/
theoremₛ countable_cover (hw : M.IsOmega w) (size : M.CardinalLessOrEqual pairs A w)
    (fn : M.IsSetFunctionFromTo pairs F A P)
    (small : ∀ i Y, Entry_d M i Y F → M.CardinalLessOrEqual pairs Y w)
    (cover : ∀ x, M.mem x X → ∃ i Y, Entry_d M i Y F ∧ M.mem x Y) :
    M.CardinalLessOrEqual pairs X w := by
  obtainₛ S,ran := ⟪ranₛ(F)⟫
  obtainₛ Y,un := ⟪⋃S⟫
  have count := small_range Z (hw.isOrdinal kp) size fn.1 fn.2.1 ran
  refine small_subset Z ?_ (ZFC.countable_union_l pairs Z hw count un ?_)
  · intro x hx
    obtain_dep ⟨i,B,ib,xb⟩ := cover x hx
    exact (un x).mpr ⟨B,(ran B).mpr ⟨i,ib⟩,xb⟩
  intro B hb
  obtain_dep ⟨i,ib⟩ := (ran B).mp hb
  exact small i B ib

theoremₛ hits_iff {Q : Structure.{u}} (e : M.Domain → Q.Domain) (inj : Function.Injective e)
    (all : ∀ a y, Q.mem y (e a) ↔ ∃ t, M.mem t a ∧ e t = y) :
    Hits_d Q (e c) (e x) (e i) (e j) ↔ Hits_d M c x i j := by
  have mem {a b} : Q.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj all
  have empty : (∀ a, ¬ Q.mem a (e c)) ↔ (∀ a, ¬ M.mem a c) := by
    refine ⟨fun no a ha => no _ (mem.mpr ha),fun no y hy => ?_⟩
    obtain ⟨a,ha,_⟩ := (all c y).mp hy
    exact no a ha
  constructor
  · rintro ⟨y,hz,iy,color⟩
    obtain ⟨a,ha,rfl⟩ := (all j y).mp hz
    exact ⟨a,ha,mem.mp iy,empty.symm.trans (color.trans mem)⟩
  rintro ⟨a,ha,ia,color⟩
  exact ⟨e a,mem.mpr ha,mem.mpr ia,empty.trans (color.trans mem.symm)⟩

end BlockSplitting

end InfinitaryCombinatorics.CountableSupport
