import DiagramLocalization

/-! The dual null incidence relation and its real codes have the same Tukey type. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace DiagramCodes
open Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B D E F G H I J L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "prod" => M.IsCartesianProduct pairs
open RandomCode

def outside (I : kpair_convention_l.Interpretation M) (w P E J : M.Domain) :
    InternalRelation M :=
  ⟨fun f => M.IsSetFunctionFromTo I f w w,fun x => M.mem x P,fun f x => ¬ Recurs_d I w E J f x⟩

theoremₛ presents_avoidance (hw : M.IsOmega w) (rect : prod N w w)
    (power : M.IsPowerSetOf P w) (code : KPair_d M c E J) (alpha : Alphabet_d pairs w E) :
    Presents Z avoidance c N w (outside pairs w P E J) := by
  intro X Y T px py rel
  obtainₛ A,space := ⟪w ⟶ w⟫ using pairs
  obtainₛ f,id' := ⟪idₛ(w)⟫ using pairs
  obtain_dep ⟨o,empty,_⟩ := hw.1.1
  have eq := Z.1.eq_of_same_members Y P fun x => (py x).trans (power x).symm
  subst Y
  refine padding Z (S₀ := outside pairs w P E J) (B := P) space (fun _ => Iff.rfl)
    ⟨f,id'.1.1⟩ ⟨o,(power o).mpr (fun x hx => (empty x hx).elim)⟩
    (fun x fx => (px x).mpr (graph_sub Z rect fx)) (fun _ h => h) ?_
  intro g hg x hx
  refine (rel g hg x hx).trans ((avoidance_iff Z hw).trans ((avoid_iff Z code alpha).trans ?_))
  exact ⟨fun h ok => ⟨hx,h ok⟩,fun h ok => (h ok).2⟩

/-- Assign a real code to every null set, and assign to a code
the full set of reals it catches. Both assignments are internal. -/
theoremₛ null_codes (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (alpha : Alphabet_d pairs w E) (part : Partition_d pairs w J) :
    (outside pairs w P E J).Reduces (CantorMass.membership pairs w P).dual pairs ∧
    (CantorMass.membership pairs w P).dual.Reduces (outside pairs w P E J) pairs := by
  obtain_dep ⟨I,ideal⟩ := CantorMass.ideal Z w P
  obtainₛ W,space := ⟪w ⟶ w⟫ using pairs
  obtain_dep ⟨b,fb,same⟩ := BaireCategory.identity_map Z (X := P) (fun _ => Iff.rfl)
  let ρ := ((((Definable.nilEnv w).push w).push P).push E).push J
  let φ : BinarySchema 4 := {
    code := closedₛ fails_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel f X : φ.denote ρ f X ↔ Fails_d pairs w P E J f X :=
    readₛ fails_sat_l pairs Z.1 ((ρ.push f).push X)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨d,fd,decode⟩ := WidthCoding.select_map Z φ ρ space ideal rel (by
    intro f fn
    obtainₛ X,cut := ⟪x ∈ P | RandomCode.recurs_sat_l(w,E,J,f,x)⟫ using pairs
    exact ⟨X,null_of_code Z hw power alpha (J := J) (fun x h => ((cut x).mp h).1) fn
      (fun x h => ((cut x).mp h).2),cut⟩)
  let ρ := (((Definable.nilEnv w).push w).push E).push J
  let φ : BinarySchema 3 := {
    code := closedₛ encodes_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel X f : φ.denote ρ X f ↔ Encodes_d pairs w E J X f :=
    readₛ encodes_sat_l pairs Z.1 ((ρ.push X).push f)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨a,fa,encode⟩ := WidthCoding.select_map Z φ ρ ideal space rel
    (fun _ small => code_null Z hw power alpha part small)
  constructor
  · refine ⟨d,b,fd,fb,?_⟩
    intro f X x y _ hx fx xy no yes
    have eq := same x y xy
    subst y
    exact no ((decode f X fx x).mpr ⟨hx,yes⟩)
  refine ⟨a,b,fa,fb,?_⟩
  intro X f x y _ _ xf xy no yes
  have eq := same x y xy
  subst y
  exact no (encode X f xf x yes)

theoremₛ null_incidence (hw : M.IsOmega w) (rect : prod N w w)
    (power : M.IsPowerSetOf P w) (code : KPair_d M c E J) (alpha : Alphabet_d pairs w E)
    (part : Partition_d pairs w J) :
    Presents Z avoidance c N w (CantorMass.membership pairs w P).dual := by
  intro X Y T px py test
  obtain ⟨l,r⟩ := presents_avoidance Z hw rect power code alpha X Y T px py test
  obtain ⟨a,b⟩ := null_codes Z hw power alpha part
  exact ⟨l.trans Z a,b.trans Z r⟩

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
