import RandomFinite

/-! Code each clopen set by a natural length and a finite set of words at that length. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomCode
open CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

section
variable (M : Structure.{u})

set_predicate Code_d / code_m (w t) in M :=
  ⟪∃ n ∈ w, ∃ A, kpair_sat_l(t,n,A) ∧ ∀ a ∈ A, a ⊆ n⟫

set_predicate Space_d / space_m (w K) in M :=
  ⟪∀ t, t ∈ K ↔ Code_d(w,t)⟫

set_predicate Shows_d / shows_m (t v) in M :=
  ⟪∃ n A X, kpair_sat_l(t,n,A) ∧ kpair_sat_l(v,n,X) ∧ words_sat_l(n,X,A)⟫

set_predicate Pattern_d / pattern_m (n A x) in M :=
  ⟪∃ a ∈ A, CantorMass.agree_sat_l(n,a,x)⟫

end

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Alphabet_d / alphabet_m (w E) in M using J :=
  ⟪∃ K, space_sat_l(w,K) ∧ Formula.satisfies_isInjectionFromTo_iff(E,K,w)⟫

include Z

theoremₛ pattern (hw : M.IsOmega w) (py : pow P w) (hn : M.mem n w)
    (valid : ∀ a, M.mem a A → M.MemberSubset a n) :
    ∃ X, M.MemberSubset X P ∧ Decided_d M P X n ∧ Words_d M n X A ∧
      ∀ x, M.mem x X ↔ M.mem x P ∧ Pattern_d M n A x := by
  obtainₛ X,cut := ⟪x ∈ P | pattern_sat_l(n,A,x)⟫
  refine ⟨X,fun x h => ((cut x).mp h).1,?_,?_,cut⟩
  · intro x hx y hy xy
    obtain_dep ⟨_,a,ha,ax⟩ := (cut x).mp hx
    exact (cut y).mpr ⟨hy,a,ha,link ax xy⟩
  intro x
  constructor
  · intro hx
    have sub := valid x hx
    exact ⟨(cut x).mpr ⟨(py x).mpr fun i h =>
      (hw.isOrdinal kp).transitive n hn i (sub i h),x,hx,agree_self n x⟩,sub⟩
  rintro ⟨hx,sub⟩
  obtain_dep ⟨_,a,ha,ax⟩ := (cut x).mp hx
  have eq := Z.1.eq_of_same_members a x fun i =>
    ⟨fun h => (ax i (valid a ha i h)).mp h,fun h => (ax i (sub i h)).mpr h⟩
  exact eq ▸ ha

theoremₛ space (hw : M.IsOmega w) (py : pow P w) : ∃ K, Space_d M w K := by
  obtainₛ U,u := ⟪𝒫(P)⟫
  obtainₛ W,rect := ⟪w × U⟫ using pairs
  obtainₛ K,cut := ⟪t ∈ W | code_sat_l(w,t)⟫
  refine ⟨K,fun t => (cut t).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain_dep ⟨n,hn,A,tag,sub⟩ := h
  exact (rect t).mpr ⟨n,hn,A,(u A).mpr (fun a ha => (py a).mpr fun i hi =>
    (hw.isOrdinal kp).transitive n hn i (sub a ha i hi)),tag⟩

/-- Encode the level as well as the clopen set. A code need not use
the first possible deciding level. -/
theoremₛ alphabet (hw : M.IsOmega w) : ∃ E, Alphabet_d pairs w E := by
  obtainₛ P,py := ⟪𝒫(w)⟫
  obtain_dep ⟨K,keys⟩ := space Z hw py
  obtain_dep ⟨B,book'⟩ := book Z w P
  obtainₛ W,rect := ⟪w × B⟫ using pairs
  have count := ZF.countable_product_l pairs zf hw (refl Z w) (countable_book Z hw py book') rect
  let φ : BinarySchema 0 := { code := closedₛ shows_m (.bound 1) .newest }
  have rel t v : φ.denote (Definable.nilEnv w) t v ↔ Shows_d M t v :=
    readₛ shows_sat_l M Z.1 (((Definable.nilEnv w).push t).push v) (.bound 1) .newest
  obtain_dep ⟨f,fn,pick⟩ := ZFC.uniformize_formula_l pairs Z φ (Definable.nilEnv w)
    (X := K) (Y := W) (by
    intro t ht
    obtain_dep ⟨n,hn,A,tag,valid⟩ := (keys t).mp ht
    obtain_dep ⟨X,xp,dec,words',_⟩ := pattern Z hw py hn valid
    obtain_dep ⟨v,code⟩ := pairs.total n X
    exact ⟨v,(rect v).mpr ⟨n,hn,X,(book' X).mpr ⟨xp,n,hn,dec⟩,code⟩,
      (rel t v).mpr ⟨n,A,X,tag,code,words'⟩⟩)
  have small : card K W := by
    refine ⟨f,fn,?_⟩
    intro t s v tv sv
    obtain_dep ⟨n,A,X,ta,nx,a⟩ := (rel t v).mp (pick t v tv)
    obtain_dep ⟨m,L,Y,sl,my,l⟩ := (rel s v).mp (pick s v sv)
    obtain ⟨rfl,rfl⟩ := pairs.injective nx my
    have eq := Z.1.eq_of_same_members A L fun x => (a x).trans (l x).symm
    subst L
    exact pairs.unique ta sl
  obtain_dep ⟨E,inj⟩ := trans Z small count
  exact ⟨E,K,keys,inj⟩

end RandomCode
end InfinitaryCombinatorics.CountableSupport
