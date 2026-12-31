import MatrixUnary
import ClassicalIteration

/-! A reading for eventual difference on the existing binary Cohen poset. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {B' R' C' J' D' V' E' I' F' G' H' K' S' U' X' Y' : M.Domain}
local_alias "fin" => Finite_d pairs
local_alias "prod" => M.IsCartesianProduct pairs
section
variable (M : Structure.{u})

set_predicate Letter_d / letter_m (A p n m) in M :=
  ⟪∃ u, kpair_sat_l(u,n,m) ∧ entry_sat_l(p,u,A)⟫

/-- A partial reading. Compatible conditions cannot disagree.
Above any prescribed cutoff there is an input whose value can
still be chosen freely. -/
set_predicate Free_d / free_m (w P Q A) in M :=
  ⟪(∀ p ∈ P, ∀ q ∈ P, ∀ n ∈ w, ∀ m ∈ w, ∀ k ∈ w,
     cmp_sat_l(P,Q,P,p,q) → Letter_d(A,p,n,m) → Letter_d(A,q,n,k) →
       Formula.satisfies_extensionalEq_iff_eq(m,k)) ∧
    ∀ p ∈ P, ∀ k ∈ w, ∃ n ∈ w, k ∈ n ∧ ∀ m ∈ w,
      ∃ q ∈ P, entry_sat_l(q,p,Q) ∧ Letter_d(A,q,n,m)⟫
end

theoremₛ letter_book (hw : M.IsOmega w) (spec : Cohen_spec_d pairs w P Q) :
    ∃ A, Free_d M w P Q A := by
  obtain_dep ⟨v,o,l,Y,X,om,empty,succ,two,square,cond,_,ord'⟩ := spec
  have eq := Z.1.eq_of_same_members v w (fun x => ⟨om.2 w hw.1 x,hw.2 v om.1 x⟩)
  subst v
  have ne : o ≠ l := fun h => empty o (h.symm ▸ succ.predecessor_mem)
  obtainₛ W,un := ⟪P ∪ X⟫
  obtainₛ A,_rel,edge := ⟪p, u ∈ W | ∃ n m, kpair_sat_l(u,n,m) ∧ Unary_d(o,l,p,n,m)⟫ using pairs
  have read p (hp : M.mem p P) n (hn : M.mem n w) m (hm : M.mem m w) :
      Letter_d M A p n m ↔ Unary_d M o l p n m := by
    constructor
    · rintro ⟨u,key,pu⟩
      obtain_dep ⟨_,_,a,b,tag,h⟩ := (edge _ _).mp pu
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M key tag
      exact h
    intro h
    obtain_dep ⟨u,key⟩ := pairs.total n m
    have ux := (square u).mpr ⟨n,hn,m,hm,key⟩
    exact ⟨u,key,(edge _ _).mpr ⟨(un _).mpr (.inl hp),(un _).mpr (.inr ux),n,m,key,h⟩⟩
  refine ⟨A,?_,?_⟩
  · rintro p hp q hq n hn m hm k hk ⟨r,rp,rq⟩ a b
    exact unary_unique Z hw ne hm hk ((read p hp n hn m hm).mp a) ((read q hq n hn k hk).mp b)
      ((cond _).mp rp.1) ((ord' _ _).mp rp.2.2).2.2 ((ord' _ _).mp rq).2.2
  intro p hp k hk
  obtain_dep ⟨n,hn,kn,fresh'⟩ := fresh_digit Z hw square ((cond p).mp hp) hk
  refine ⟨n,hn,kn,?_⟩
  intro m hm
  obtain_dep ⟨r,fr,pr,word⟩ := write_word Z hw square ((two o).mpr (.inl rfl))
    ((two l).mpr (.inr rfl)) ((cond p).mp hp) hn fresh' hm
  have hr := (cond r).mpr fr
  exact ⟨r,hr,(ord' _ _).mpr ⟨hr,hp,pr⟩,(read r hr n hn m hm).mpr word⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate CohenLetters_d / cohenLetters_m () in M using I :=
  ⟪∀ w P Q, Formula.satisfies_isOmega_iff(w) → cohen_sat_l(w,P,Q) → ∃ A, Free_d(w,P,Q,A)⟫

noncomputable def cohenLetters : Sentence := ⟨cohenLetters_m,cohenLetters_m_freeClosed⟩

theoremₛ derives_cohen_letters : Derives ZFC cohenLetters := by
  apply Values.derive_on_countable_grounds
  intro N C _ _ η
  let I := kpair_interpretation_l N C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))
  exact (cohenLetters_sat_l I C.1 η).mpr fun _ _ _ => letter_book C

end Matrix
end InfinitaryCombinatorics.CountableSupport
