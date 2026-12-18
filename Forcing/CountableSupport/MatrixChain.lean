import MatrixGrid
import YesMetaZFC.Model.Forcing.Iteration.FiniteSupport.RecursionCCC

/-! The chain condition at all columns, including intervals without forcing. -/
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

noncomputable def chainBody : Formula 1 2 := ccc_exists_m .newest (.bound 1)
theorem chainClosed : chainBody.FreeClosed := ccc_exists_m_freeClosed _ _ rfl rfl

variable (M : Structure.{u}) in
attribute [local simp] chainClosed in
set_predicate ChainCheck_d / chainCheck_m (B R b A T) in M
    using (2 : Nat), chainBody, chainClosed satisfies chainCheck_read_l :=
  ⟪force_at_anchor_sat_l(rowₛ[A,T],B,R,B,b,T)⟫

theoremₛ chainCheck_sat_l (M : Structure.{u}) (hE : Extensional M) {n}
    (ρ : Env M n) (B R b A T : Term n) :
    Formula.satisfies ρ (chainCheck_m B R b A T) ↔
      Forces_d M (B.eval ρ) (R.eval ρ) (B.eval ρ) chainBody
        (ord_env_l M (A.eval ρ) (T.eval ρ)) (b.eval ρ) := by
  simp only [chainCheck_read_l M hE,ChainCheck_d]
  apply forces_env_l hE chainBody chainClosed
  exact Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))

variable (M : Structure.{u}) in
set_predicate Loaded_d / loaded_m (δ b S F G) in M :=
  ⟪∀ i j, j ∈ δ → Formula.satisfies_isSuccessor_iff(j,i) →
    ∀ B R E I A T t, entry_sat_l(i,B,F) → entry_sat_l(i,R,G) →
      entry_sat_l(j,E,F) → entry_sat_l(j,I,G) → Pick_d(S,i,A,T,t) →
      Named_d(B,R,b,A,T,t) ∧ row_next_sat_l(i,B,R,b,A,T,t,E,I)⟫

variable (M : Structure.{u}) in
set_predicate Chain_d / chain_m (δ b S F G) in M :=
  ⟪∀ i j, j ∈ δ → Formula.satisfies_isSuccessor_iff(j,i) →
    ∀ B R A T t, entry_sat_l(i,B,F) → entry_sat_l(i,R,G) →
      Pick_d(S,i,A,T,t) → chainCheck_sat_l(B,R,b,A,T)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate AllCCC_d / allCCC_m (w F G) in M using I :=
  ⟪∀ i B R, entry_sat_l(i,B,F) → entry_sat_l(i,R,G) → ccc_sat_l(w,B,R,B)⟫

/-- The given plan is actually executed if each requested triple
is a named iterand at its own prefix. -/
theoremₛ loaded (hw : M.IsOmega w) (ps : Plan_d M S) (it : Run pairs w b δ S F G)
    (valid : ∀ i j, M.mem j δ → M.SuccessorOf j i → ∀ B R A T t,
      ent i B F → ent i R G → Pick_d M S i A T t → Named_d M B R b A T t) :
    Loaded_d M δ b S F G := by
  intro i j hj succ B R E I A T t hb hr he hi pick
  rcases branch Z hw ps it succ hb hr he hi with ⟨P,Q,r,other,named,next⟩ | ⟨off,_⟩
  · obtain ⟨rfl,rfl,rfl⟩ := pick_unique ps pick other
    exact ⟨named,next⟩
  exact (off ⟨A,T,t,pick,valid i j hj succ B R A T t hb hr pick⟩).elim

/-- Apply YesMetaZFC's two-step and finite-support limit ccc
theorems. The additional induction case is a literal idle stage. -/
theoremₛ chain (hw : M.IsOmega w) (ps : Plan_d M S) (it : Run pairs w b δ S F G)
    (ccc : Chain_d M δ b S F G) : AllCCC_d pairs w F G := by
  let stage i := ∀ B R, ent i B F → ent i R G → Ccc_d M pairs w B R B
  have sys := it.1
  intro j E I he hi
  refine (sys.conditions.1.mem ((sys.conditions.2.2 j).mpr ⟨E,he⟩)).induction stage ?_ ?_ E I he hi
  · obtainₛ C,law := ⟪i ∈ j | ¬ ∀ B R, entry_sat_l(i,B,F) → entry_sat_l(i,R,G) →
      ccc_sat_l(w,B,R,B)⟫ using pairs
    exact ⟨C,law⟩
  intro i oi ih D V hd hv
  rcases oi.classify Z.1 with zero | ⟨k,_,succ⟩ | lim
  · intro X ant
    obtain_dep ⟨e,empty,ew⟩ := hw.1.1
    apply ZF.exists_inclusionInjection zf pairs
    intro p hp
    have row := (sys.stages i D V hd hv).rows p (ant.1 p hp).1
    have eq : p = e := Z.1.eq_of_same_members p e fun v => iff_of_false (by
      intro vp
      obtain_dep ⟨k,s,key⟩ := row.graph v vp
      exact zero k (row.domain k s ⟨v,key,vp⟩)) (empty v)
    exact eq.symm ▸ ew
  · obtain_dep ⟨B,R,hb,hr⟩ := prefix_rows Z sys hd succ.predecessor_mem
    have prior := ih k succ.predecessor_mem B R hb hr
    rcases branch Z hw ps it succ hb hr hd hv with ⟨A,T,t,pick,named,next⟩ | ⟨_,rfl,rfl⟩
    · exact row_next_ccc_l Z hw (sys.stages k B R hb hr) succ prior named.2.1 named.2.2.2.1
        (ccc k i ((sys.conditions.2.2 i).mpr ⟨D,hd⟩) succ B R A T t hb hr pick) next
    exact prior
  exact row_stage_ccc_l Z sys hw lim it.2.1 hd hv (fun k P Q hk hp hq => ih k hk P Q hp hq)

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate ChainLaw_d / chainLaw_m () in M using I, hE :=
  ⟪∀ w b δ S F G, Formula.satisfies_isOmega_iff(w) → Plan_d(S) → run_sat_l(w,b,δ,S,F,G) →
    Chain_d(δ,b,S,F,G) → AllCCC_d(w,F,G)⟫

noncomputable def chainLaw : Sentence := ⟨chainLaw_m,chainLaw_m_freeClosed⟩

theoremₛ derives_chain : Derives ZFC chainLaw := by
  apply Values.derive_on_countable_grounds
  intro N C _ _ η
  let I := kpair_interpretation_l N C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))
  exact (chainLaw_sat_l I C.1 η).mpr fun _ _ _ _ _ _ hw ps it ccc => chain C hw ps it ccc

end Matrix
end InfinitaryCombinatorics.CountableSupport
