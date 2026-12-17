import BoundQuotient
import EventualNumbers
import UnboundedLimit

/-! Decisions of tail bounds in the finite support limit argument. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace WeakBounding
open YesMetaZFC.SetTheory.Combinatorics
variable {w X N b B R D V F K H G L p f g k n δ γ α : M.Domain}

/-- Countable directedness is required only in the ground. -/
def Directed (I : kpair_convention_l.Interpretation M) (w X : M.Domain) : Prop :=
  ∀ A, M.MemberSubset A X → M.CardinalLessOrEqual I A w →
    ∃ g, M.mem g X ∧ ∀ x, M.mem x A → LeStar M w x g

theoremₛ space_directed (hw : M.IsOmega w) (space : M.IsFunctionSpace pairs N w w) :
    Directed pairs w N := by
  intro A sub count
  obtain_dep ⟨g,hg,all⟩ := ev_countable_bound_l pairs zf hw space sub count
  exact ⟨g,hg,fun x hx => (Characteristics.eventual Z hw x g).mpr (all x hx)⟩

variable (M : Structure.{u}) in
set_predicate Certified_d / certified_m (H G B g k) in M :=
  ⟪∃ p ∈ G, p ∈ B ∧ Bounding.mark_sat_l(H,g,k,p)⟫

variable (M : Structure.{u}) in
set_predicate Escape_d / escape_m (w X H G B k x) in M :=
  ⟪∀ g ∈ X, certified_sat_l(H,G,B,g,k) → ¬ Values.eventually_sat_l(w,x,g)⟫

variable (M : Structure.{u}) in
private set_predicate Ceiling_d / ceiling_m (X H G B k i a) in M :=
  ⟪∀ g ∈ X, certified_sat_l(H,G,B,g,k) → k ∈ i → ∀ v, entry_sat_l(i,v,g) →
    (Formula.satisfies_extensionalEq_iff_eq(v,a) ∨ v ∈ a)⟫

/-- At a fixed stage and a fixed cutoff, a coordinatewise bounded
subfamily cannot be cofinal in an unbounded family. The simultaneous
bound is formed in this model, even when the original bound lives later. -/
theoremₛ escape (hw : M.IsOmega w) (ub : UnboundedFamily pairs w X) (hk : M.mem k w)
    (point : ∀ i, M.mem i w → ∃ a, M.mem a w ∧ ∀ g, M.mem g X →
      Certified_d M H G B g k → M.mem k i → ∀ v, Entry_d M i v g → v = a ∨ M.mem v a) :
    ∃ x, M.mem x X ∧ Escape_d M w X H G B k x := by
  let ρ := (((((Definable.nilEnv w).push X).push H).push G).push B).push k
  let φ : BinarySchema 5 := {
    code := closedₛ ceiling_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i a : φ.denote ρ i a ↔ Ceiling_d M X H G B k i a :=
    readₛ ceiling_sat_l M Z.1 ((ρ.push i).push a)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨t,ft,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro i hi
    obtain_dep ⟨a,ha,test⟩ := point i hi
    exact ⟨a,ha,(rel i a).mpr test⟩)
  obtain_dep ⟨x,hx,no⟩ := ub.2 t ft
  refine ⟨x,hx,fun g hg cert xg => no ((Characteristics.eventual Z hw x t).mpr
    (ev_le_trans_l pairs kp hw (ub.1 g hg) ft ((Characteristics.eventual Z hw x g).mp xg)
      ((Characteristics.eventual Z hw g t).mp ⟨k,hk,?_⟩)))⟩
  intro i _ ki v a iv ia
  exact (rel i a).mp (law i a ia) g hg cert ki v iv

include Z in
/-- A certificate in a row means that one of the conditions of that row
was used in the original membership table. Both the full generic and
its cut give this same test. -/
theorem certified_iff {P : Structure.{u}} (z : P.Models ZFC)
    (e : M.Domain → P.Domain) (inj : Function.Injective e)
    (all : ∀ a y, P.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {U : M.Domain → Prop} {T : P.Domain}
    (filter : ∀ y, P.mem y T ↔ ∃ p, U p ∧ e p = y) :
    Certified_d P (e H) T (e B) (e g) (e k) ↔
      ∃ p, U p ∧ M.mem p B ∧ Bounding.Mark_d M H g k p := by
  constructor
  · rintro ⟨q,hq,qb,mark⟩
    obtain ⟨p,hp,rfl⟩ := (filter q).mp hq
    obtain_dep ⟨a,i,m,ag,ik⟩ := Bounding.mark_pull Z z e inj all mark
    exact ⟨p,hp,(image_member_l e inj all).mp qb,inj ag ▸ inj ik ▸ m⟩
  rintro ⟨p,hp,pb,mark⟩
  exact ⟨e p,(filter _).mpr ⟨p,hp,rfl⟩,(image_member_l e inj all).mpr pb,
    Bounding.mark_image e all mark⟩

end WeakBounding


end InfinitaryCombinatorics.CountableSupport
