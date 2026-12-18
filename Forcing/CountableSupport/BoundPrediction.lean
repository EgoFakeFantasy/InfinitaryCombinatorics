import BoundPrefix
import QuotientApproximation

/-! Simultaneous finite predictions by internal dependent choice. The order can be a quotient. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Bounding

variable {ω W D V b p q r s f g h i j x y n k H Y : M.Domain}

variable (M : Structure.{u}) in
set_predicate Step_d / step_m (ω V H i p q) in M :=
  ⟪entry_sat_l(q,p,V) ∧ answers_sat_l(ω,H,i,q)⟫

variable (M : Structure.{u}) in
set_predicate Chosen_d / chosen_m (F H i x) in M :=
  ⟪∃ j q, Formula.satisfies_isSuccessor_iff(j,i) ∧ entry_sat_l(j,q,F) ∧ mark_sat_l(H,i,x,q)⟫

/-- Make one internal descending sequence and a real whose every
finite restriction can be realized below the starting condition. -/
theoremₛ choose_answers (hw : M.IsOmega ω) (T : Table M ω D V H) (hp : M.mem p D) :
    ∃ f, M.IsSetFunctionFromTo pairs f ω ω ∧
      ∀ n, M.mem n ω → ∃ q, M.mem q D ∧ Entry_d M q p V ∧
        ∀ i, M.mem i n → ∀ x, Entry_d M i x f → Mark_d M H i x q := by
  let η := (((Definable.nilEnv V).push ω).push V).push H
  let φ : UnarySchema (3+2) := {
    code := closedₛ step_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law i a b : φ.denote ((η.push i).push a) b ↔ Step_d M ω V H i a b :=
    readₛ step_sat_l M Z.1 (((η.push i).push a).push b)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F, fn, start, steps⟩ := ZFC.indexed_choice_l pairs Z φ η hw hp (by
    intro i a hi ha
    obtain_dep ⟨b, hb, ba, ans⟩ := T.total a ha i hi
    exact ⟨b, hb, (law i a b).mpr ⟨ba, ans⟩⟩)
  have advance i j a b ij ia jb := (law i a b).mp (steps i j a b ij ia jb)
  let ρ := (Definable.nilEnv V).push V
  let ψ : BinarySchema 1 := { code := closedₛ entry_m .newest (.bound 1) (.bound 2) }
  have rel a b : ψ.denote ρ a b ↔ Entry_d M b a V :=
    readₛ entry_sat_l M Z.1 ((ρ.push a).push b) .newest (.bound 1) (.bound 2)
  have chain := ZF.rel_chain_l pairs zf ψ ρ hw fn
    (fun a b c ha hb hc h g => (rel a c).mpr (T.trans c b a hc hb ha
      ((rel b c).mp g) ((rel a b).mp h)))
    (fun i j a b ij ia jb => (rel a b).mpr (advance i j a b ij ia jb).1)
  let δ := ((Definable.nilEnv F).push F).push H
  let θ : BinarySchema 2 := { code := closedₛ chosen_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have answer i x : θ.denote δ i x ↔ Chosen_d M F H i x :=
    readₛ chosen_sat_l M Z.1 ((δ.push i).push x) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,hf,pick⟩ := ZFC.uniformize_formula_l pairs Z θ δ (X := ω) (Y := ω) (by
    intro i hi
    obtain_dep ⟨j,ij,hj⟩ := hw.1.2 i hi
    obtain_dep ⟨a,_,ia⟩ := fn.2.2 i hi
    obtain_dep ⟨b,_,jb⟩ := fn.2.2 j hj
    obtain_dep ⟨x,hx,m⟩ := (advance i j a b ij ia jb).2
    exact ⟨x,hx,(answer i x).mpr ⟨j,b,ij,jb,m⟩⟩)
  have ord := hw.isOrdinal kp
  refine ⟨f,hf,fun n hn => ?_⟩
  obtain_dep ⟨q, hq, nq⟩ := fn.2.2 n hn
  have later j a (hj : M.mem j ω) (ja : Entry_d M j a F)
      (le : ¬ M.mem n j) : Entry_d M q a V := by
    rcases ord.wellOrder.linear.compare j hj n hn with eq | jn | nj
    · have same := Z.1.eq_of_same_members j n eq
      subst j
      exact fn.1.2 n q a nq ja ▸ T.refl q hq
    · exact (rel a q).mp (chain j n a q jn ja nq)
    exact (le nj).elim
  obtain_dep ⟨o, empty, ho⟩ := hw.1.1
  refine ⟨q, hq, later o p ho (start o empty) (empty n), fun i hi x ix => ?_⟩
  obtain_dep ⟨j,b,succ,jb,m⟩ := (answer i x).mp (pick i x ix)
  have hj := fn.input_mem_of_pairMember jb
  have hb := fn.output_mem_of_pairMember jb
  have qb := later j b hj jb (by
    intro nj
    rcases (succ n).mp nj with ni | eq
    · exact KP.mem_irrefl_d kp n ((ord.mem hn).transitive i hi n ni)
    exact KP.mem_irrefl_d kp n ((Z.1.eq_of_same_members n i eq).symm ▸ hi))
  exact T.down b q hb hq qb i x m

/-- Descend inside the model, deciding one coordinate after another.
The cofinal family supplies one bound independent of the requested
length. The finite witnesses are allowed to depend on that length. -/
theoremₛ predict (hw : M.IsOmega ω) (T : Table M ω D V H)
    (cof : Cofinal_d pairs ω W) (hp : M.mem p D) :
    ∃ g, M.mem g W ∧ ∀ n, M.mem n ω → ∃ q, M.mem q D ∧ Entry_d M q p V ∧ Hit_d M H n q g := by
  obtain_dep ⟨f,hf,realize⟩ := choose_answers Z hw T hp
  obtain_dep ⟨g,hg,lt⟩ := cof.2 f hf
  refine ⟨g,hg,fun n hn => ?_⟩
  obtain_dep ⟨q,hq,qp,hit⟩ := realize n hn
  refine ⟨q,hq,qp,fun i hi => ?_⟩
  have iw := (hw.isOrdinal kp).transitive n hn i hi
  obtain_dep ⟨x,_,ix⟩ := hf.2.2 i iw
  obtain_dep ⟨y,_,iy⟩ := (cof.1 g hg).2.2 i iw
  exact ⟨x,y,iy,lt i x y ix iy,hit i hi x ix⟩

end Bounding
end InfinitaryCombinatorics.CountableSupport
