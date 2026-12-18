import StrictTower

/-! Definable recursion for pair constraints and distributivity below the tower number. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Towers
open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.FilterZF
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N μ θ κ o η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "inf" => Sp_inf_d pairs w
local_alias "fe" => Fe_subset_d pairs w
local_alias "seq" => fun F i => M.IsSetFunction pairs F ∧ M.IsDomainOf pairs i F

/-- Use transfinite dependent choice once for a definable extension rule.
The consumer gets the rows and their pairwise constraints, with no quantification
over external partial histories in the conclusion. -/
theoremₛ build (hw : M.IsOmega w) (ao : ord α)
    (Q : M.Domain → M.Domain → Prop) (R : M.Domain → M.Domain → M.Domain → M.Domain → Prop)
    {k : Nat} (φ : BinarySchema k) (ρ : Env M k)
    (rel : ∀ F y, φ.denote ρ F y ↔ ∃ i, M.IsDomainOf pairs i F ∧ Q i y ∧
      ∀ j x, ent j x F → R j i x y)
    (step : ∀ i F, M.mem i α → seq F i → (∀ j x, ent j x F → Q j x) →
      (∀ j k x y, M.mem j k → ent j x F → ent k y F → R j k x y) →
        ∃ y, Q i y ∧ ∀ j x, ent j x F → R j i x y) :
    ∃ F, seq F α ∧ (∀ i x, ent i x F → Q i x) ∧
      ∀ i j x y, M.mem i j → ent i x F → ent j y F → R i j x y := by
  have result {F a} (o : ord a) (hist : M.IsRecursiveSequence pairs (φ.denote ρ) F a) i x
      (ix : ent i x F) : Q i x ∧ ∀ j y, M.mem j i → ent j y F → R j i y x := by
    have ia := (hist.1.2.2 i).mpr ⟨x,ix⟩
    obtain_dep ⟨G,cut,ok⟩ := hist.2 i ia x ix
    obtain_dep ⟨l,dom,q,r⟩ := (rel G x).mp ok
    have eq := dom.eq Z.1 (cut.isDomainOf hist.1.2.2 (o.transitive.memberSubset ia))
    subst l
    exact ⟨q,fun j y ji jy => r j y ((cut.2 j y).mpr ⟨ji,jy⟩)⟩
  obtain_dep ⟨F,run⟩ := ZFC.transfinite_dependent_choice_l pairs Z hw ao φ ρ (by
    intro i G hi hist
    have rule := result (ao.mem hi) hist
    obtain_dep ⟨y,q,r⟩ := step i G hi hist.1.2 (fun j x jx => (rule j x jx).1)
      (fun j k x y jk jx ky => (rule k y ky).2 j x jk jx)
    exact ⟨y,(rel G y).mpr ⟨i,hist.1.2.2,q,r⟩⟩)
  exact ⟨F,run.1.2,fun i x ix => (result ao run i x ix).1,
    fun i j x y ij ix jy => (result ao run j y jy).2 i x ij ix⟩

theoremₛ self_card (A : M.Domain) : card A A :=
  ZF.exists_inclusionInjection zf pairs (fun _ => id)

theoremₛ trans_card (ab : card A B) (bc : card B C) : card A C := by
  obtain_dep ⟨f,hf⟩ := ab
  obtain_dep ⟨g,hg⟩ := bc
  exact ZF.exists_compositionInjection zf pairs hf hg

theoremₛ common (hw : M.IsOmega w) (po : ord p) (closed : Closed pairs w p)
    (ao : ord α) (size : card α p) (hs : inf s) (sq : seq F α)
    (sets : ∀ i A, ent i A F → inf A ∧ fe A s)
    (down : ∀ i j A B, M.mem i j → ent i A F → ent j B F → fe B A) :
    ∃ X, inf X ∧ fe X s ∧ ∀ i A, ent i A F → fe X A := by
  by_cases non : ∃ i, M.mem i α
  · obtain_dep ⟨i,hi⟩ := non
    obtain_dep ⟨A,ia⟩ := (sq.2 i).mp hi
    obtain_dep ⟨X,hx,low⟩ := lower Z hw po closed ao size sq (fun j B jb => (sets j B jb).1) down
    exact ⟨X,hx,fe_subset_trans_l pairs zf hw (low i A ia) (sets i A ia).2,low⟩
  exact ⟨s,hs,reflexive Z hw s,fun i A ia => (non ⟨i,(sq.2 i).mpr ⟨A,ia⟩⟩).elim⟩

section
variable (I : kpair_convention_l.Interpretation M)

private set_predicate Meet_d / meet_m (w e s F y) in M using I :=
  ⟪∃ i, Formula.satisfies_isDomain_iff(i,F) ∧
    (sp_inf_sat_l(w,y) ∧ fe_subset_sat_l(w,y,s) ∧ ∃ D, entry_sat_l(i,D,e) ∧ y ∈ D) ∧
    ∀ j x, entry_sat_l(j,x,F) → fe_subset_sat_l(w,y,x)⟫
end

/-- The internal distributivity estimate 𝔱 ≤ 𝔥. The last lower bound
is for a sequence of length p itself. -/
theoremₛ distribute (hw : M.IsOmega w) (po : ord p) (closed : Closed pairs w p)
    (hs : inf s) (size : card G p) (dense : ∀ D, M.mem D G → Sp_dense_d pairs w D) :
    ∃ X, inf X ∧ fe X s ∧ ∀ D, M.mem D G → M.mem X D := by
  by_cases non : ∃ D, M.mem D G
  · obtain_dep ⟨D,hd⟩ := non
    obtain_dep ⟨u,ui⟩ := size
    obtain_dep ⟨e,ef,back⟩ := ZF.injection_retract_l pairs zf ui (fun _ => id) hd
    let ρ := (((Definable.nilEnv w).push w).push e).push s
    let φ : BinarySchema 3 := {
      code := closedₛ meet_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    have rel F y : φ.denote ρ F y ↔ Meet_d pairs w e s F y :=
      readₛ meet_sat_l pairs Z.1 ((ρ.push F).push y)
        (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
    let Q := fun i y => inf y ∧ fe y s ∧ ∃ D, ent i D e ∧ M.mem y D
    let R := fun (_ _ x y : M.Domain) => fe y x
    obtain_dep ⟨F,sq,sets,down⟩ := build Z hw po Q R φ ρ rel (by
      intro i T hi st rows chain
      obtain_dep ⟨X,hx,xs,low⟩ := common Z hw po closed (po.mem hi)
        (ZF.exists_inclusionInjection zf pairs (po.transitive.memberSubset hi)) hs st
        (fun j A ja => ⟨(rows j A ja).1,(rows j A ja).2.1⟩) chain
      obtain_dep ⟨E,he,ie⟩ := ef.2.2 i hi
      obtain_dep ⟨y,hy,yx⟩ := (dense E he).2.1 X hx
      exact ⟨y,⟨(dense E he).1 y hy,fe_subset_trans_l pairs zf hw yx xs,E,ie,hy⟩,
        fun j x jx => fe_subset_trans_l pairs zf hw yx (low j x jx)⟩)
    obtain_dep ⟨X,hx,xs,low⟩ := common Z hw po closed po (self_card Z p) hs sq
      (fun i A ia => ⟨(sets i A ia).1,(sets i A ia).2.1⟩) down
    refine ⟨X,hx,xs,?_⟩
    intro E he
    obtain_dep ⟨i,hi,ei⟩ := ui.1.2.2 E he
    obtain_dep ⟨y,iy⟩ := (sq.2 i).mp hi
    obtain_dep ⟨_,_,A,ia,ya⟩ := sets i y iy
    have eq := ef.1.2 i A E ia (back E i ei)
    exact (dense E he).2.2 y (eq ▸ ya) X hx (low i y iy)
  exact ⟨s,hs,reflexive Z hw s,fun D hd => (non ⟨D,hd⟩).elim⟩

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
