import BinarySchedule
import SlalomPadding

/-! Converting a front of bounded size to possible name values. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace BinaryTree
open YesMetaZFC.SetTheory.Descriptive
variable {ω B S A T p q r s t x y u v a n m k i j : M.Domain}
local_alias "sp" => Fseq_space_d pairs ω B S
local_alias "perf" => Perfect_d pairs ω B S

open Miller
variable {b : Bool}
local_alias "ord" => Order pairs ω B S A T b

variable {X H J N L K : M.Domain}

variable {D V W Y E C G d l f h z w c o Z₀ P F U g : M.Domain}

variable (M : Structure.{u}) in
private set_predicate Reply_d / reply_m (A H v i x y) in M :=
  ⟪∃ r ∈ A, above_sat_l(x,v,r) ∧ Bounding.mark_sat_l(H,i,y,r)⟫

/-- Take one answer per cone of the prepared front. Any extension of
the fusion passes through one of these cones and can be restricted to it. -/
theoremₛ front_word (hw : M.IsOmega ω) (pos : ord) (table : Bounding.Table M ω A T H)
    (valid : Narrow.Valid M a H) (alphabet : Narrow.Positive_d pairs ω a)
    (im : Entry_d M i m a) (hl : M.mem l ω) (below : M.MemberSubset q v)
    (response : Responds_d pairs ω A H v l d) (id' : M.mem i d)
    (capacity : ∀ L, Level_d pairs v l L → M.CardinalLessOrEqual pairs L k) :
    ∃ t, Narrow.Possible_d pairs A T H q i k m t := by
  obtainₛ L,law := ⟪x ∈ v | Formula.satisfies_isSequenceOfLength_iff(x,l)⟫ using pairs
  let ρ := ((((Definable.nilEnv v).push A).push H).push v).push i
  let φ : BinarySchema 4 := {
    code := closedₛ reply_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel x y : φ.denote ρ x y ↔ Reply_d M A H v i x y :=
    readₛ reply_sat_l M Z.1 ((ρ.push x).push y)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := L) (Y := m) (by
    intro x hx
    obtain ⟨xv,xl⟩ := (law x).mp hx
    obtain_dep ⟨r,hr,cone,hit⟩ := response x xv xl
    obtain_dep ⟨y,_,mark⟩ := hit i id'
    exact ⟨y,valid r i y mark m im,(rel x y).mpr ⟨r,hr,cone,mark⟩⟩)
  apply Narrow.candidates Z (alphabet.2 i m im) (capacity L (fun x => (law x).mp)) fn
  intro r hr rq
  have tree := ((pos.cond r).mp hr).1
  obtain_dep ⟨s,hs,_⟩ := tree.2.2.2.1
  obtain_dep ⟨x,xr,xl,_⟩ := through Z hw tree hs hl
  have sub : M.MemberSubset r v := go ((pos.edge r q).mp rq).2.2 below
  obtain_dep ⟨y,_,xy⟩ := fn.2.2 x ((law x).mpr ⟨sub x xr,xl⟩)
  obtain_dep ⟨u,hu,cone,mark⟩ := (rel x y).mp (pick x y xy)
  obtain_dep ⟨p,hp,pu⟩ := covered Z hw pos hr hu xr (fun t ht => cone t (sub t ht))
  exact ⟨p,hp.1,hp.2.2,x,y,xy,table.down u p hu hp.1 pu i y mark⟩

end BinaryTree
end InfinitaryCombinatorics.CountableSupport
