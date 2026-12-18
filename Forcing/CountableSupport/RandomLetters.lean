import RandomAlphabet

/-! A total alphabet of clopen letters with the geometric budget at each index. -/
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
variable (J : kpair_convention_l.Interpretation M)

set_predicate Price_d / price_m (i n A) in M using J :=
  ⟪∃ j D U, Formula.satisfies_isSuccessor_iff(j,i) ∧
    Formula.satisfies_isPowerSet_iff(D,j) ∧ Formula.satisfies_isPowerSet_iff(U,n) ∧
    CantorMass.upper_sat_l(D,A,U)⟫

set_predicate Charged_d / charged_m (E i v n A) in M using J :=
  ⟪∃ t, entry_sat_l(t,v,E) ∧ kpair_sat_l(t,n,A) ∧ Price_d(i,n,A)⟫

set_predicate Lit_d / lit_m (E i v x) in M using J :=
  ⟪∃ n A, Charged_d(E,i,v,n,A) ∧ pattern_sat_l(n,A,x)⟫

set_predicate Letter_d / letter_m (P E i v X) in M using J :=
  ⟪∀ x, x ∈ X ↔ x ∈ P ∧ Lit_d(E,i,v,x)⟫

end

theoremₛ read (alpha : Alphabet_d pairs w E)
    (charge : Charged_d pairs E i v n A) (x : M.Domain) :
    Lit_d pairs E i v x ↔ Pattern_d M n A x := by
  refine ⟨?_,fun h => ⟨n,A,charge,h⟩⟩
  rintro ⟨m,B,⟨s,sv,sb,_⟩,h⟩
  obtain_dep ⟨t,tv,ta,_⟩ := charge
  obtain_dep ⟨_,_,inj⟩ := alpha
  have eq := inj.2 t s v tv sv
  subst s
  obtain ⟨rfl,rfl⟩ := pairs.injective ta sb
  exact h

theoremₛ letter (P E i v : M.Domain) : ∃ X, Letter_d pairs P E i v X := by
  obtainₛ X,cut := ⟪x ∈ P | lit_sat_l(E,i,v,x)⟫ using pairs
  exact ⟨X,cut⟩

/-- Decoding is total. An index with no properly paid entry denotes
the empty set, so a name can be read on the whole forcing. -/
theoremₛ decode (hw : M.IsOmega w) (py : pow P w) (alpha : Alphabet_d pairs w E)
    (sj : M.SuccessorOf j i) (h : Letter_d pairs P E i v X) :
    Clopen_d M w P X ∧ Tiny_d pairs w j X := by
  by_cases pos : ∃ n A, Charged_d pairs E i v n A
  · obtain_dep ⟨n,A,charge⟩ := pos
    obtain_dep ⟨t,tv,ta,k,D,U,s,d,u,up⟩ := charge
    have jeq := s.eq Z.1 sj
    subst k
    obtain_dep ⟨K,keys,inj⟩ := alpha
    obtain_dep ⟨m,hm,B,tb,sub⟩ := (keys t).mp (inj.1.input_mem_of_pairMember tv)
    obtain ⟨rfl,rfl⟩ := pairs.injective ta tb
    obtain_dep ⟨Y,yp,dec,a,cut⟩ := pattern Z hw py hm sub
    have eq := Z.1.eq_of_same_members X Y fun x => (h x).trans
      ((and_congr Iff.rfl (read Z (w := w) (E := E) (i := i) (v := v) (n := n) (A := A) ⟨K,keys,inj⟩ ⟨t,tv,ta,j,D,U,sj,d,u,up⟩ x)).trans (cut x).symm)
    subst Y
    exact ⟨⟨yp,n,hm,dec⟩,D,d,CantorMass.start Z hw py hm dec u a up⟩
  have empty x (hx : M.mem x X) : False := by
    obtain_dep ⟨_,n,A,c,_⟩ := (h x).mp hx
    exact pos ⟨n,A,c⟩
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  exact ⟨⟨fun x hx => (empty x hx).elim,o,ho,fun x hx => (empty x hx).elim⟩,
    tiny_empty Z hw j empty⟩

/-- A clopen budget may be witnessed later than the first deciding
level. Go to a common level before forming the code. -/
theoremₛ encode (hw : M.IsOmega w) (py : pow P w) (alpha : Alphabet_d pairs w E)
    (sj : M.SuccessorOf j i) (cl : Clopen_d M w P X) (small : Tiny_d pairs w j X) :
    ∃ v, M.mem v w ∧ Letter_d pairs P E i v X := by
  obtain_dep ⟨l,hl,dec⟩ := cl.2
  obtain_dep ⟨D,d,k,hk,large⟩ := small
  obtain_dep ⟨n,hn,ln,kn⟩ := join_nat Z hw hl hk
  obtain_dep ⟨A,a⟩ := words Z n X
  obtainₛ U,u := ⟪𝒫(n)⟫
  obtain_dep ⟨t,tag⟩ := pairs.total n A
  have valid y (hy : M.mem y A) := ((a y).mp hy).2
  obtain_dep ⟨K,keys,inj⟩ := alpha
  obtain_dep ⟨v,hv,tv⟩ := inj.1.2.2 t ((keys t).mpr ⟨n,hn,A,tag,valid⟩)
  have charge : Charged_d pairs E i v n A :=
    ⟨t,tv,tag,j,D,U,sj,d,u,large n hn kn U A u a⟩
  refine ⟨v,hv,?_⟩
  intro x
  have law := read Z (w := w) ⟨K,keys,inj⟩ charge x
  have exactAt := later dec ln
  constructor
  · intro hx
    obtain_dep ⟨b,_,bn,_,_,patch⟩ := decompose Z n x
    have bp := (py b).mpr (fun i h => (hw.isOrdinal kp).transitive n hn i (bn i h))
    have bx := patch_on patch
    exact ⟨cl.1 x hx,law.mpr ⟨b,(a b).mpr ⟨exactAt x hx b bp (flip bx),bn⟩,bx⟩⟩
  rintro ⟨xp,h⟩
  obtain_dep ⟨b,hb,bx⟩ := law.mp h
  exact exactAt b ((a b).mp hb).1 x xp bx

end RandomCode
end InfinitaryCombinatorics.CountableSupport
