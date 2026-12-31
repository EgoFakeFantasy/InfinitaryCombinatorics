import Formalizations.CHBracket.AlternatingExtension
import Formalizations.CHBracket.AlternatingSteps

/-!
# The even coordinates add reals

Identify the actual generic over the prefix quotient, then use the
perfect-tree splitting argument in that quotient. A later collapse
does not erase the disagreement with all reals of the prefix.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Run
variable {κ : S.Domain} (P : Run S κ)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))

variable {γ α β B R C T D V : S.Domain} {U : S.Domain → Prop}
local notation "cut" => (fun p => S.mem p B ∧ U p)
local notation "early" => P.ext B R (fun p => S.mem p B ∧ U p)
local notation "late" => P.ext D V U

theorem tree_names (h : P.Row α B R) (t : P.TreeStep α B R C T) :
    ∃ A L u, Row_next_d S α B R P.b A L u C T ∧
      Forces_d S B R B (preord_m .newest (.bound 1)) (ord_env_l S A L) P.b ∧
      names (Definable.nameSchema Sacks.formula) (Definable.nilEnv P.ω) B R P.b A L u := by
  obtain ⟨A,L,u,a,r⟩ := t
  obtain ⟨_,_,_,_,_,_,_,p,_,uniq⟩ :=
    Definable.ordered_factor P.z _ Sacks.ordered (Definable.nilEnv P.ω) α B R P.b (P.stable h).1
  obtain ⟨rfl,rfl,rfl⟩ := uniq A L u a
  exact ⟨A,L,u,r,p,a⟩

theorem tree_generic (h : P.Row α B R) (l : P.Row β C T) (fin : P.Row κ D V)
    (s : S.SuccessorOf β α) (before : S.MemberSubset β κ) (t : P.TreeStep α B R C T)
    (gen : Generic_d S D V D U) {j} (pre : PrefixMap P.z B R D V U j) :
    ∃ η : Env early 3, Formula.satisfies η Sacks.formula.code.erase ∧
      ∃ H, (late).MemberSubset H (j (η.bound 1)) ∧
        Generic_d early (η.bound 1) (η.bound 2) (η.bound 1) (fun q => j q ∈ H) := by
  obtain ⟨A,L,u,r,p,a⟩ := P.tree_names h t
  obtain ⟨nt,na,nu,_,_,_,_,_,force⟩ := (Definable.decode P.z Sacks.formula _ _ _ _ _ _ _).mp a
  have O := (P.stable h).1.order
  have Q := (P.stable l).1.order
  have link := P.linked h l (fun i hi => (s i).mpr (.inl hi))
  obtain ⟨k,g⟩ := prefix_model P.z Q (P.stable fin).1.order (P.linked l fin before) gen
  obtain ⟨X,vx⟩ := name_value_l (R := R) (z := B) (U := cut) na
  obtain ⟨J,vj⟩ := name_value_l (R := R) (z := B) (U := cut) nt
  obtain ⟨y,vy⟩ := name_value_l (R := R) (z := B) (U := cut) nu
  let η : Env early 3 := (((Definable.nilEnv X).push J).push X).push y
  let σ := (((Definable.nilEnv B).push L).push A).push u
  have vals : ∀ i, Qval_d S B R B cut (σ.bound i) (η.bound i) :=
    Fin.cases vy (Fin.cases vx (Fin.cases vj (fun i => Fin.elim0 i)))
  have gb := P.base h pre.generic
  have sat := (forcing_closed_truth_l (ZFC.models_zf_l P.z) O pre.generic
    Sacks.formula.code.erase Sacks.formula.code.closed σ η vals).mp
      ⟨P.b,gb,force P.b gb.1 (pre.generic.proper P.b gb).2⟩
  exact ⟨η,sat,lift_generic P.z O Q link r p pre g vx vj⟩

theorem new_real (h : P.Row α B R) (l : P.Row β C T) (fin : P.Row κ D V)
    (s : S.SuccessorOf β α) (before : S.MemberSubset β κ) (t : P.TreeStep α B R C T)
    (gen : Generic_d S D V D U) (ez : (late).Models ZFC) {j} (pre : PrefixMap P.z B R D V U j)
    {v : (late).Domain} (nat : (late).IsOmega v) :
    ∃ g, (late).IsSetFunctionFromTo (pairing ez) g v v ∧ ∀ y, j y ≠ g := by
  obtain ⟨η,sat,H,sub,g⟩ := P.tree_generic h l fin s before t gen pre
  obtain ⟨w,_,_,wn,pos⟩ := Sacks.presents _ pre.zfc η sat
  have eq := PrefixMap.same_omega P.z pre (P.stable fin).1.order gen wn nat
  subst v
  obtain ⟨f,fn,new⟩ := BinaryTree.fresh pre.zfc ez wn pos j pre.injective pre.full sub g
  refine ⟨f,fn,?_⟩
  intro y eq
  subst f
  obtain ⟨o,_,ho⟩ := nat.1.1
  obtain ⟨i,_,_,x,z,ix,iz,ne⟩ := new y
    (reflect_graph pre.zfc ez j pre.injective pre.full fn) o ho
  exact ne (fn.1.2 i z x iz ix)


theorem even_large {γ α} (e : Oc_tag_d I 0 γ α) (o : S.IsOrdinal α) : S.MemberSubset γ α := by
  have z := ZFC.models_zf_l P.z
  obtain ⟨og,t,r,x,two,zr,rt,m,a⟩ := e
  have eq := (ZF.ordinalAddition_zero_iff z I zr).mp a
  subst x
  have ot := (show S.IsOrdinalTwo t from two).isOrdinal (ZF.modelsKP z)
  rcases ZF.ordinalMultiplication_right_eq_or_mem z I ot ⟨r,rt⟩ og m with rfl | lt
  · exact fun _ h => h
  · exact o.transitive.memberSubset lt

/-- A strict prefix may itself end between the two coordinates.
The Sacks row of block γ starts at or above γ. -/
theorem fresh (lim : S.IsLimitOrdinal κ) (i : S.mem γ κ)
    (h : P.Row γ B R) (fin : P.Row κ D V) (gen : Generic_d S D V D U)
    (ez : (late).Models ZFC) {j} (pre : PrefixMap P.z B R D V U j)
    {v : (late).Domain} (nat : (late).IsOmega v) :
    ∃ g, (late).IsSetFunctionFromTo (pairing ez) g v v ∧ ∀ y, j y ≠ g := by
  obtain ⟨α,β,δ,_,A,L,C,T,_,_,d,e,s,_,r,_,a,c,_,t,_⟩ := P.block lim i
  have bk := lim.1.transitive.memberSubset d β r.predecessor_mem
  have ak := lim.1.transitive.memberSubset bk α s.predecessor_mem
  obtain ⟨k,map⟩ := prefix_model P.z (P.stable a).1.order (P.stable fin).1.order
    (P.linked a fin (lim.1.transitive.memberSubset ak)) gen
  obtain ⟨l,comm,_⟩ := PrefixMap.factor P.z pre map (P.linked h a (P.even_large e (lim.1.mem ak)))
  obtain ⟨g,fn,new⟩ := P.new_real a c fin s (lim.1.transitive.memberSubset bk) t gen ez map nat
  exact ⟨g,fn,fun y eq => new (l y) ((comm y).trans eq)⟩

/-- The lower bound is stated at the actual cofinality of the old
length in the final model. No preservation of that length is assumed. -/
theorem lower {cf} (c : S.IsCofinality I cf κ) (large : S.mem P.ω cf)
    (fin : P.Row κ D V) (gen : Generic_d S D V D U) {e} (m : P.Ground D V U e)
    {ν μ X} (cof : (late).IsCofinality (pairing m.zfc) ν (e κ)) (lt : μ ∈ ν)
    (size : (late).CardinalLessOrEqual (pairing m.zfc) X μ) :
    ¬ (late).IsFunctionSpace (pairing m.zfc) X (e P.ω) (e P.ω) := by
  obtain ⟨_,seq⟩ := c.hasCofinalSequence
  obtain ⟨_,f,chk,_,_,_,no⟩ := missing_of_fresh P.z P.hw P.it.1 P.it.2.1
    (P.stable fin).2 c large fin.1 fin.2 gen
    (fun i a b => P.fresh seq.isLimitOrdinal i ⟨a,b⟩ fin gen)
  have eq : f = e := by
    funext x
    obtain ⟨s,u,_,_⟩ := zf_check_l S (ZFC.models_zf_l P.z) (P.stable fin).1.base x
    exact qval_unique_l (chk x s u) (m.checks x s u)
  subst f
  exact no ν μ X cof lt size

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
