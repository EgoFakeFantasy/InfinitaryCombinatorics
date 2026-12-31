import CantorBatch
import LocalReduction

/-! The inclusion order on null sets reduces to localization at any width. -/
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

open WidthCoding

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Decode_d / decode_m (w P B f E s Y) in M using J :=
  ⟪∃ G, (∀ i ∈ w, ∃ U, entry_sat_l(i,U,G) ∧ aggregate_sat_l(w,B,f,E,s,i,U)) ∧
    ∀ x, x ∈ Y ↔ x ∈ P ∧ ∀ k ∈ w, tail_sat_l(w,G,k,x)⟫

theoremₛ decode (hw : M.IsOmega w) (power : pow P w) (book' : Book_d M w P B)
    (names : M.IsSetInjectionFromTo pairs E B w) (fh : M.IsSetFunctionFromTo pairs h w w)
    (ff : M.IsSetFunctionFromTo pairs f w w) (pay : ∀ i m, ent i m f → Allows_d pairs h i m)
    (bound : WidthCoding.Bounded pairs w h s) :
    ∃ Y, Null_d pairs w P Y ∧ Decode_d pairs w P B f E s Y := by
  obtainₛ Q,qp := ⟪𝒫(P)⟫
  let ρ := (((((Definable.nilEnv w).push w).push B).push f).push E).push s
  let φ : BinarySchema 5 := {
    code := closedₛ aggregate_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i U : φ.denote ρ i U ↔ Aggregate_d pairs w B f E s i U :=
    readₛ aggregate_sat_l pairs Z.1 ((ρ.push i).push U)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨G,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := Q) (by
    intro i _
    obtain_dep ⟨U,hu,agg⟩ := aggregate Z book' qp f E s i
    exact ⟨U,hu,(rel i U).mpr agg⟩)
  have row i U (iu : ent i U G) := (rel i U).mp (law i U iu)
  have ok i U hi (iu : ent i U G) := aggregate_cost Z hw book' names fh ff pay bound hi (row i U iu)
  obtainₛ Y,cut := ⟪x ∈ P | ∀ k ∈ w, tail_sat_l(w,G,k,x)⟫
  refine ⟨Y,limsup_null Z hw power (F := G)
    ⟨fun i U V _ => fn.1.2 i U V,fun i U hi iu => open_of_clopen (ok i U hi iu).1,
      fun i l U hi r hl iu => light Z P ((ok i U hi iu).2 l hl r)⟩
    (fun x h => ((cut x).mp h).1) (fun x h => ((cut x).mp h).2),G,?_,cut⟩
  intro i hi
  obtain_dep ⟨U,_,iu⟩ := fn.2.2 i hi
  exact ⟨U,iu,row i U iu⟩

theoremₛ sound (hw : M.IsOmega w) (book' : Book_d M w P B)
    (names : M.IsSetInjectionFromTo pairs E B w) (small : Null_d pairs w P X)
    (a : Encode_d pairs w P f E X g) (b : Decode_d pairs w P B f E s Y)
    (hit : Captures M w g s) : M.MemberSubset X Y := by
  obtain_dep ⟨t,ht,late⟩ := hit
  obtain_dep ⟨F,test,often,encode'⟩ := a
  obtain_dep ⟨G,row,read⟩ := b
  intro x hx
  refine (read x).mpr ⟨small.1 x hx,?_⟩
  intro k hk
  obtain_dep ⟨l,hl,tl,kl⟩ := join_nat Z hw ht hk
  obtain_dep ⟨i,hi,il,C,ic,xc⟩ := often x hx l hl
  obtain_dep ⟨U,iu,I,cut,un⟩ := row i hi
  have cb := (book' C).mpr (test.2 i C ic).1
  obtain_dep ⟨a,ha,ca⟩ := names.1.2.2 C cb
  have ia := late i hi (fun h => il (tl i h)) a ha (encode' i C ic a ca)
  exact ⟨i,hi,fun h => il (kl i h),U,iu,
    (un x).mpr ⟨C,(cut C).mpr ⟨cb,⟨a,ca,ia⟩,(test.2 i C ic).2⟩,xc⟩⟩

def inclusion (J : kpair_convention_l.Interpretation M) (w P : M.Domain) : InternalRelation M :=
  ⟨Null_d J w P,Null_d J w P,M.MemberSubset⟩

def membership (J : kpair_convention_l.Interpretation M) (w P : M.Domain) : InternalRelation M :=
  ⟨fun x => M.mem x P,Null_d J w P,M.mem⟩

/-- The two maps are sets in the model. This direction works for
every width, including widths with finite liminf. -/
theoremₛ to_local {Slot : M.Domain → Prop} {R' : M.Domain → M.Domain → Prop}
    (hw : M.IsOmega w) (power : pow P w) (fh : M.IsSetFunctionFromTo pairs h w w)
    (slots : ∀ s, M.mem s S ↔ Slot s) (bound : ∀ s, Slot s → WidthCoding.Bounded pairs w h s)
    (capture : ∀ g s, R' g s → Captures M w g s) :
    (inclusion pairs w P).Reduces (localization pairs w Slot R') pairs := by
  obtain_dep ⟨I,mem⟩ := ideal Z w P
  obtain_dep ⟨B,dict⟩ := book Z w P
  obtain_dep ⟨E,names⟩ := countable_book Z hw power dict
  obtain_dep ⟨f,ff,pay⟩ := allowances Z hw fh
  obtainₛ N,space := ⟪w ⟶ w⟫ using pairs
  let ρ := ((((Definable.nilEnv w).push w).push P).push f).push E
  let φ : BinarySchema 4 := {
    code := closedₛ encode_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel X g : φ.denote ρ X g ↔ Encode_d pairs w P f E X g :=
    readₛ encode_sat_l pairs Z.1 ((ρ.push X).push g)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨a,fa,enc⟩ := select_map Z φ ρ mem space rel
    (fun _ => encode Z hw power dict names ff)
  let ρ := (((((Definable.nilEnv w).push w).push P).push B).push f).push E
  let φ : BinarySchema 5 := {
    code := closedₛ decode_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel s Y : φ.denote ρ s Y ↔ Decode_d pairs w P B f E s Y :=
    readₛ decode_sat_l pairs Z.1 ((ρ.push s).push Y)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨b,fb,dec⟩ := select_map Z φ ρ slots mem rel
    (fun s hs => decode Z hw power dict names fh ff pay (bound s hs))
  exact ⟨a,b,fa,fb,fun X g s Y small _ xg sy hit =>
    sound Z hw dict names small (enc X g xg) (dec s Y sy) (capture g s hit)⟩

end CantorMass
end InfinitaryCombinatorics.CountableSupport
