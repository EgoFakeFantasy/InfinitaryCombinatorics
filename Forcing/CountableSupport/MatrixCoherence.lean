import MatrixSyntax
import ClassicalIteration

/-! Coherence of finite-support matrix iterations in object ZFC. -/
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

/-- A local hypothesis at each successor suffices. Limits require
no comparison assumption on either row. -/
theoremₛ along (enum : Nat → M.Domain) (onto : Function.Surjective enum) (hw : M.IsOmega w)
    (low : Row_system_d pairs δ F G b) (high : Row_system_d pairs δ H K b)
    (fs : Row_system_supp_d pairs false w F) (gs : Row_system_supp_d pairs false w H)
    (steps : Along_d M probe δ b F G H K) (hg : M.mem γ δ) : Column_d M F G H K γ := by
  refine induction Z hw low high fs gs ?_ hg
  intro i j hj succ ih E I X Y he hi hx hy
  obtain_dep ⟨B,R,hb,hr⟩ := prefix_rows Z low he succ.predecessor_mem
  obtain_dep ⟨D,V,hd,hv⟩ := prefix_rows Z high hx succ.predecessor_mem
  have sub := ih B R D V hb hr hd hv
  rcases steps i j hj succ B R D V E I X Y hb hr hd hv he hi hx hy sub with parked | active
  · have eq := Z.1.eq_of_same_members E B parked.1
    have eq' := Z.1.eq_of_same_members I R parked.2
    subst E I
    exact trans Z (high.stages j X Y hx hy).order sub
      (of_link Z (high.links i j D V X Y hd hv hx hy
        ((high.conditions.1.mem hj).transitive.memberSubset succ.predecessor_mem)))
  obtain_dep ⟨A,T,P,S,t,W,U,⟨nt,pre,C,J,left,repr⟩,⟨ns,big,C',J',right,repr'⟩,pool,ext⟩ := active
  have l := low.stages i B R hb hr
  have r := high.stages i D V hd hv
  have sq : Square M B R D V b A T P S W U C J C' J' :=
    ⟨l.order,r.order,sub,left,right,nt,ns,pool,ext⟩
  exact sq.next Z enum onto pre big l r repr repr'

noncomputable def coherence : Sentence :=
  ⟨coherence_m false probe,coherence_m_freeClosed false probe⟩

/-- Object ZFC proves coherence of finite-support rows of
arbitrary ordinal length. Countability is local to completeness. -/
theoremₛ derives_coherence : Derives ZFC coherence := by
  apply Values.derive_on_countable_grounds
  intro N C enum onto η
  let J := kpair_interpretation_l N C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))
  apply (coherence_sat_l J C.1 false probe η).mpr
  intro w δ b F G H K hw low high steps γ hg
  exact along C enum onto hw low.1 high.1 low.2 high.2 steps hg

/-- Read coherence on the actual rows of any model, without a
countability hypothesis on its domain. -/
theoremₛ columns (hw : M.IsOmega w)
    (low : Rows_d pairs false w δ b F G) (high : Rows_d pairs false w δ b H K)
    (steps : Along_d M probe δ b F G H K) (hg : M.mem γ δ) : Column_d M F G H K γ := by
  have sat := FirstOrderSemantics.sound_l Z derives_coherence
  rw [Structure.satisfiesSentence_iff] at sat
  exact (coherence_sat_l pairs Z.1 false probe (Definable.nilEnv w)).mp
    (sat (fun _ => w)) w δ b F G H K hw low high steps γ hg

end Matrix
end InfinitaryCombinatorics.CountableSupport
