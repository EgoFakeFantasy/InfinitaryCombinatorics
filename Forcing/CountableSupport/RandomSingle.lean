import RandomInitial
import RandomSafe

/-! The single-step master theorem for countable sequences of random tests. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomTree
open RandomCode CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal YesMetaZFC.SetTheory.Descriptive
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "aux" => Miller.Poset_d pairs w B R S
local_alias "order" => TreeFactor.TreeOrder_d (M := M) Laver.test w A T S
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "pool" => Pool_d pairs w S A B T D Q E J x k N I
local_alias "spaceD" => Arena_d pairs w A Q D
local_alias "playSeq" => Play pairs w S A T B R Q N I V o σ X H U p z
local_alias "fused" => Miller.Fusion M S H q
local_alias "schedule" => M.IsSetInjectionFromTo pairs σ N w
local_alias "prepared" => Ready M w S A T Q N

section
variable (I : kpair_convention_l.Interpretation M)

/-- A single master meets one member of the proposed sequence,
protects the corresponding batch from that index on, and protects
one column of every test in the hull densely below it. -/
set_predicate Answer_d / answer_m (w A T Q E J N x F) in M using I :=
  ⟪∃ k ∈ w, ∃ a p H l q, entry_sat_l(k,a,F) ∧ tag_sat_l(a,p,H,l) ∧
    p ∈ A ∧ H ∈ Q ∧ l ∈ w ∧ below_sat_l(A,T,A,q,p) ∧ mstr_sat_l(A,T,A,N,q) ∧
    keeps_sat_l(w,A,T,E,J,x,k,l,H,q) ∧ secure_sat_l(w,A,T,Q,E,J,N,x,k,q)⟫

set_predicate Wins_d / wins_m (w A T Q E J W N) in M using I :=
  ⟪∀ x, RandomCode.passes_sat_l(w,E,J,N,x) → ∀ F ∈ N,
    Formula.satisfies_isFunctionFromTo_iff(F,w,W) → Answer_d(w,A,T,Q,E,J,N,x,F)⟫

set_predicate Base_d / base_m (w A T Q E J W C) in M using I :=
  ⟪∀ χ R N, hsub_sat_l(w,χ,R,N) → w ∈ N → C ∈ N → Wins_d(w,A,T,Q,E,J,W,N)⟫

set_predicate Single_d / single_m (w A T) in M using I :=
  ⟪∀ Q E J V W, RandomCode.stock_sat_l(w,A,T,Q) →
    RandomCode.alphabet_sat_l(w,E) → RandomCode.partition_sat_l(w,J) →
    Formula.satisfies_isCartesianProduct_iff(V,A,Q) →
    Formula.satisfies_isCartesianProduct_iff(W,V,w) → ∃ C, Base_d(w,A,T,Q,E,J,W,C)⟫
end

/-- No CH, standardness, transitivity or extra closure on the hull.
The parameter C is fixed before the hull, point and sequence. -/
theoremₛ single (hw : M.IsOmega w) (m : aux) (trees : Trees M w S A T B) :
    Single_d pairs w A T := by
  intro Q E J V W bank alpha part pr rect
  obtainₛ P,py := ⟪𝒫(w)⟫
  obtain_dep ⟨D,space⟩ := arena Z hw m trees.sub Q
  obtain_dep ⟨C,law⟩ := OnHulls.both Z (ready Z hw m bank)
    (OnHulls.both Z (seeds_in Z m trees space pr rect)
      (survivors Z hw py alpha part m trees bank space))
  refine ⟨C,?_⟩
  intro χ τ N hull wn cn x pass F fn seq
  obtain ⟨prep,seed,start⟩ := law χ τ N hull wn cn
  obtain_dep ⟨G,gn,g,make⟩ := seed F fn seq
  obtain_dep ⟨k,hk,z,I,kz,hz,good⟩ := start x pass G gn g
  obtain_dep ⟨a,p,H,l,t,h,ka,code,c,flags⟩ := make k z kz
  obtain_dep ⟨p',H',l',hp,hq,hl,other⟩ := triple Z pr rect (seq.output_mem_of_pairMember ka)
  obtain ⟨ep,eh,el⟩ := tag_eq other code
  subst p' H' l'
  have aN := hull_lookup Z hull seq.1 fn (hull_nat Z hull wn k hk) ka
  have hn := (tag_from Z hull aN code).2.1
  obtain_dep ⟨σ,inj⟩ := hull.2.2.2.2.1
  obtain_dep ⟨o,empty,_⟩ := hw.1.1
  obtain_dep ⟨V',X,F',U,run⟩ := play Z hw m trees space good hull empty prep.pos inj hn hq hz c
  obtain_dep ⟨q,f,qa,sub⟩ := fusion Z hw m trees run
  have mas := master Z hw m trees space good inj prep run f qa
  exact ⟨k,hk,a,p,H,l,q,ka,code,hp,hq,hl,
    ⟨qa,mas.2.1,(trees.le q p).mpr ⟨qa,hp,sub⟩⟩,mas,
    keeps Z hw m trees space bank good inj prep run f empty c hn flags,
    secure Z hw m trees space bank good inj prep run f⟩

end RandomTree
end InfinitaryCombinatorics.CountableSupport
