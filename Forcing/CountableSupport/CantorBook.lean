import CantorTests
import YesMetaZFC.SetTheory.Card.CountableUnion

/-! A countable dictionary of all clopen sets, inside each model. -/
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

variable (M : Structure.{u}) in
set_predicate Book_d / book_m (w P B) in M :=
  ⟪∀ X, X ∈ B ↔ clopen_sat_l(w,P,X)⟫

include Z in
theoremₛ book (w P : M.Domain) : ∃ B, Book_d M w P B := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ B,cut := ⟪X ∈ Q | clopen_sat_l(w,P,X)⟫
  exact ⟨B,fun X => (cut X).trans ⟨And.right,fun h => ⟨(pq X).mpr h.1,h⟩⟩⟩

include Z in
theoremₛ read_words (power : pow P w) (nw : M.MemberSubset n w)
    (dx : Decided_d M P X n) (a : Words_d M n X A)
    (dy : Decided_d M P Y n) (b : Words_d M n Y A)
    (xp : M.MemberSubset X P) : M.MemberSubset X Y := by
  intro x hx
  obtain_dep ⟨t,_,tn,_,_,p⟩ := decompose Z n x
  have tx := patch_on p
  have tp := (power t).mpr (fun i h => nw i (tn i h))
  have ta := (a t).mpr ⟨dx x hx t tp (flip tx),tn⟩
  exact dy t ((b t).mp ta).1 x (xp x hx) tx

/-- An internal level of the clopen algebra embeds in the
powerset of the finite cube. -/
theoremₛ finite_level (hw : M.IsOmega w) (power : pow P w)
    (hn : M.mem n w) (bounded : ∀ X, M.mem X I → M.MemberSubset X P ∧ Decided_d M P X n) :
    fin I := by
  obtainₛ U,u := ⟪𝒫(n)⟫
  obtainₛ V,v := ⟪𝒫(U)⟫
  obtainₛ f,fn,read := ⟪X ∈ I ↦ A ∈ V | words_sat_l(n,X,A)⟫ using pairs
  case total => exact fun X _ => words Z n X
  case unique => exact fun _ _ A B a b => Z.1.eq_of_same_members _ _ fun x => (a x).trans (b x).symm
  case bound => exact fun _ A _ a => (v A).mpr (fun x hx => (u x).mpr ((a x).mp hx).2)
  obtain_dep ⟨m,hm,size⟩ := ZF.finite_power_l zf pairs hw (small_words Z hw hn u) v
  refine ⟨m,hm,trans Z ⟨f,fn,?_⟩ size⟩
  intro X Y A xa ya
  obtain ⟨hx,a⟩ := (read X A).mp xa
  obtain ⟨hy,b⟩ := (read Y A).mp ya
  obtain ⟨xp,dx⟩ := bounded X hx
  obtain ⟨yp,dy⟩ := bounded Y hy
  have nw := (hw.isOrdinal kp).transitive.memberSubset hn
  exact Z.1.eq_of_same_members X Y (fun x => ⟨read_words Z power nw dx a dy b xp x,
    read_words Z power nw dy b dx a yp x⟩)

theoremₛ countable_book (hw : M.IsOmega w) (power : pow P w) (book' : Book_d M w P B) :
    card B w := by
  obtainₛ Q,q := ⟪𝒫(B)⟫
  obtainₛ f,fn,read := ⟪n ∈ w ↦ I ∈ Q | ∀ X, X ∈ I ↔ X ∈ B ∧ decided_sat_l(P,X,n)⟫ using pairs
  case total =>
    intro n _
    obtainₛ I,cut := ⟪X ∈ B | decided_sat_l(P,X,n)⟫
    exact ⟨I,cut⟩
  case unique => exact fun _ _ A C a c => Z.1.eq_of_same_members _ _ fun x => (a x).trans (c x).symm
  case bound => exact fun _ I _ r => (q I).mpr (fun X hx => ((r X).mp hx).1)
  obtainₛ R,ran := ⟪ranₛ(f)⟫
  obtainₛ U,un := ⟪⋃R⟫
  have ord := hw.isOrdinal kp
  refine trans Z (inc Z ?_) (ZFC.countable_union_l pairs Z hw
    (small_range Z ord (refl Z w) fn.1 fn.2.1 ran) un ?_)
  · intro X hx
    obtain_dep ⟨_,n,hn,d⟩ := (book' X).mp hx
    obtain_dep ⟨I,_,ni⟩ := fn.2.2 n hn
    exact (un X).mpr ⟨I,(ran I).mpr ⟨n,ni⟩,(((read n I).mp ni).2 X).mpr ⟨hx,d⟩⟩
  intro I hi
  obtain_dep ⟨n,ni⟩ := (ran I).mp hi
  obtain ⟨hn,r⟩ := (read n I).mp ni
  obtain_dep ⟨m,hm,size⟩ := finite_level Z hw power hn (I := I) (by
    intro X hx
    obtain ⟨xb,d⟩ := (r X).mp hx
    exact ⟨((book' X).mp xb).1,d⟩)
  exact trans Z size (inc Z (ord.transitive.memberSubset hm))

end CantorMass
end InfinitaryCombinatorics.CountableSupport
