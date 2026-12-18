import RandomTreeLaw
import CheckedLaw

/-! The sequence criterion yields dense avoidance for any old set of positive outer measure. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomPreservation
open RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

section
variable (I : kpair_convention_l.Interpretation M)

/-- Positive outer measure, without a measurability restriction. -/
set_predicate Positive_d / positive_m (w X) in M using I :=
  ⟪∃ P, Formula.satisfies_isPowerSet_iff(P,w) ∧ X ⊆ P ∧ ¬ null_sat_l(w,P,X)⟫

set_predicate Escapes_d / escapes_m (w A T E J X H q) in M using I :=
  ⟪∃ x ∈ X, ∃ j ∈ w, ∃ k ∈ w, ∀ r ∈ A, entry_sat_l(r,q,T) →
    RandomCode.miss_sat_l(w,E,J,x,k,j,H,r)⟫
end

noncomputable def schema : BinarySchema 0 :=
  { code := closedₛ positive_m (.bound 1) .newest }

def Positive (N : Structure.{u}) (C : N.Models ZFC) := Positive_d (pairing C)

theorem read (N : Structure.{u}) (C : N.Models ZFC) (ρ : Env N 2) :
    Formula.satisfies ρ schema.code.erase ↔ Positive N C (ρ.bound 1) (ρ.bound 0) :=
  positive_sat_l (pairing C) C.1 ρ (.bound 1) .newest

def Avoids (I : kpair_convention_l.Interpretation M) (w A T E J X : M.Domain) : Prop :=
  ∀ H, Decisions_d M w A T H → ∀ p, M.mem p A →
    ∃ q, Below_d M A T A q p ∧ Escapes_d I w A T E J X H q

theoremₛ constant_trials (pr : prod V A Q) (rect : prod W V w)
    (hp : M.mem p A) (hq : M.mem H Q) (hl : M.mem l w) :
    ∃ F, func F w W ∧ ∀ k a, ent k a F → RandomTree.Tag_d M a p H l := by
  obtain_dep ⟨a,c⟩ := RandomTree.tag Z p H l
  have aw := triple_mem Z pr rect hp hq hl c
  obtainₛ F,f,law := ⟪k ∈ w ↦ y ∈ W | y = a⟫ using pairs
  exact ⟨F,f,fun k y ky => ((law k y).mp ky).2.symm ▸ c⟩

/-- In the constant trial, asking for one column gives an escape in
the first column itself. The start index still depends on the test. -/
theoremₛ avoids_of_single (hw : M.IsOmega w) (step : Single_d pairs w A T)
    (alpha : Alphabet_d pairs w E) (part : Partition_d pairs w J)
    (pos : Positive_d pairs w X) : Avoids pairs w A T E J X := by
  obtain_dep ⟨P,py,sub,large⟩ := pos
  obtain_dep ⟨Q,bank⟩ := stock Z w A T
  obtainₛ V,pr := ⟪A × Q⟫ using pairs
  obtainₛ W,rect := ⟪V × w⟫ using pairs
  obtain_dep ⟨C,win⟩ := step Q E J V W bank alpha part pr rect
  obtain_dep ⟨B,toTest⟩ := reflect_tests Z hw py alpha J
  obtain_dep ⟨c,bc⟩ := (pairs).total B C
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨l,s,hl⟩ := hw.1.2 o ho
  intro H dec p hp
  obtain_dep ⟨F,f,same⟩ := constant_trials Z pr rect hp ((bank H).mpr dec) hl
  obtain_dep ⟨χ,I,N,_,_,hull,_,fn,_,wn,cn,_⟩ := ng_family_forcing_l (δ := w) (b := c)
    Z hw f.1 f.1 (ZF.finite_countable_l pairs zf hw (ZF.finite_empty_l pairs zf hw empty))
  obtain ⟨bn,nc⟩ := hull_coords Z hull cn bc
  obtain_dep ⟨x,hx,rand⟩ := randoms Z hw py hull.2.2.2.2.1 large sub
  obtain_dep ⟨k,hk,a,r,G,m,q,ka,code,_,_,_,qr,_,keep,_⟩ :=
    win χ I N hull wn nc x (toTest χ I N hull wn bn x rand) F fn f
  obtain ⟨er,eg,em⟩ := RandomTree.tag_eq code (same k a ka)
  subst r G m
  exact ⟨q,qr,x,hx,o,ho,k,hk,fun r hr rq => keep r hr rq o s.predecessor_mem⟩

end RandomPreservation
end InfinitaryCombinatorics.CountableSupport
