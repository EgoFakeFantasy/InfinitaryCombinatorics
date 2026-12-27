import Formalizations.CHBracket.HistoryCoding

/-!
# The relation induced by equality of history codes

Equal indices match points of the two histories. The relation is
total in each direction and preserves both strict order and the
colour to the terminal vertex.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

namespace ErdosRado
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate Matched_d / matched_m (f g x y) in M using I :=
  ⟪∃ m, Formula.satisfies_orderedPairMem_iff(x,m,f) ∧
    Formula.satisfies_orderedPairMem_iff(y,m,g)⟫

structure Presentation (w c R C : M.Domain) where
  b : M.Domain
  H : M.Domain
  f : M.Domain
  vertex : M.mem b c
  history : History_d I w R b H
  codes : Records_d I w R b H f C

variable {I} {w c R C : M.Domain} {x y u v n : M.Domain}
  {A B : Presentation I w c R C}

def Match (A B : Presentation I w c R C) (x y : M.Domain) := Matched_d I A.f B.f x y

namespace Match

theorem symm (h : Match A B x y) : Match B A y x := by
  obtain ⟨m,a,b⟩ := h
  exact ⟨m,b,a⟩

theorem left (h : Match A B x y) : M.mem x A.H :=
  h.elim fun _ k => A.codes.1.1.input_mem_of_pairMember k.1

theorem right (h : Match A B x y) : M.mem y B.H := h.symm.left

theorem transport (h : Match A B x y) (k : Match A B u v) (a : x = u ∨ M.mem x u)
    (hn : M.mem n w) (e : Edge_d I R x A.b n) :
    (y = v ∨ M.mem y v) ∧ Edge_d I R y B.b n := by
  have hx := h.left
  have hu := k.left
  obtain ⟨m,hm,hm'⟩ := h
  obtain ⟨l,hl,hl'⟩ := k
  have mw := A.codes.1.1.output_mem_of_pairMember hm
  have lw := A.codes.1.1.output_mem_of_pairMember hl
  have row : Row_d I R A.b A.H A.f m l n := ⟨x,hx,u,hu,hm,hl,a,e⟩
  obtain ⟨y',_,v',_,p,q,g,d⟩ := (B.codes.2 m mw l lw n hn).mp
    ((A.codes.2 m mw l lw n hn).mpr row)
  obtain rfl := B.codes.1.2 y' y m p hm'
  obtain rfl := B.codes.1.2 v' v l q hl'
  exact ⟨g,d⟩

theorem colour (h : Match A B x y) (hn : M.mem n w) (e : Edge_d I R x A.b n) :
    Edge_d I R y B.b n := (h.transport h (.inl rfl) hn e).2

theorem total (hc : M.IsOrdinal c) (paint : Paint_d I w c R)
    (B : Presentation I w c R C) (hx : M.mem x A.H) : ∃ y, Match A B x y := by
  have xc := hc.transitive _ A.vertex _ (A.history.1 _ hx)
  obtain ⟨n,hn,e⟩ := (paint x xc _ A.vertex).1
  obtain ⟨m,hm,p⟩ := A.codes.1.1.2.2 x hx
  have row : Row_d I R A.b A.H A.f m m n := ⟨x,hx,x,hx,p,p,.inl rfl,e⟩
  obtain ⟨y,_,_,_,q,_⟩ := (B.codes.2 m hm m hm n hn).mp
    ((A.codes.2 m hm m hm n hn).mpr row)
  exact ⟨y,m,p,q⟩

theorem order (zf : M.Models ZF) (hc : M.IsOrdinal c) (paint : Paint_d I w c R)
    (h : Match A B x y) (k : Match A B u v) (l : M.mem x u) : M.mem y v := by
  have xc := hc.transitive _ A.vertex _ (A.history.1 _ h.left)
  obtain ⟨n,hn,e⟩ := (paint x xc _ A.vertex).1
  rcases (h.transport k (.inr l) hn e).1 with rfl|a
  · obtain ⟨m,p,q⟩ := h
    obtain ⟨r,g,t⟩ := k
    obtain rfl := B.codes.1.1.1.2 _ _ _ q t
    obtain rfl := A.codes.1.2 _ _ _ p g
    exact (KP.mem_irrefl_d (ZF.modelsKP zf) _ l).elim
  exact a

end Match

end ErdosRado

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
