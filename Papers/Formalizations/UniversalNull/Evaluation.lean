import Formalizations.UniversalNull.GenericBoolean
import ClassicalIteration

/-! From membership truth values to a Boolean homomorphism. The
coefficients live in B itself; no identification of B with a regular-open
presentation is assumed. The homomorphism need not preserve infinite joins. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
variable {A B R S D V z b F G T x y a d t : M.Domain}

section
variable (I : kpair_convention_l.Interpretation M)
set_predicate Evaluation_d / evaluation_m (A R B S z F G h) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(h,A,B) ∧ entry_sat_l(z,z,h) ∧
    (∀ x y m i j k, entry_sat_l(x,i,h) → entry_sat_l(y,j,h) → entry_sat_l(m,k,h) →
      BooleanZF.meet_sat_d(A,R,x,y,m) → BooleanZF.meet_sat_d(B,S,i,j,k)) ∧
    (∀ x n i j, entry_sat_l(x,i,h) → entry_sat_l(n,j,h) → BooleanZF.imp_sat_l(A,R,x,z,n) →
      BooleanZF.imp_sat_l(B,S,i,z,j)) ∧
    ∀ x p i, (entry_sat_l(x,p,F) ∨ entry_sat_l(x,p,G)) → entry_sat_l(x,i,h) → entry_sat_l(p,i,S)⟫

set_predicate Evaluate_d / evaluate_m () bound in M using I :=
  ⟪∀ A R B S z D V b F G, BooleanZF.cba_sat_l(A,R,z) → BooleanZF.cba_sat_l(B,S,z) →
    positivePart_sat_l(B,S,z,D,V) → b ∈ D → (∀ p ∈ B, entry_sat_l(p,b,S)) →
    rules_sat_l(A,R,z,D,V,b,F) → rules_sat_l(A,R,z,D,V,b,G) → cross_sat_l(A,R,z,D,V,F,G) →
    ∃ h, Evaluation_d(A,R,B,S,z,F,G,h)⟫
end

theoremₛ coefficients (alg : BooleanZF.Cba_d pairs B S z)
    (part : PositivePart_d M B S z D V) (graph : Graph_d zf D V b t A T) :
    ∃ h, M.IsSetFunctionFromTo pairs h A B ∧
      ∀ x y, ent x y h → ∀ Ω, Generic_d M D V D Ω →
        (Ω y ↔ ∃ W, ent x W T ∧ ∃ p, Ω p ∧ M.mem p W) := by
  obtain_dep ⟨P,pow,fn,_⟩ := graph
  have sub W (hw : M.mem W P) : M.MemberSubset W B :=
    fun p hp => ((part.1 p).mp ((pow W).mp hw p hp)).1
  obtainₛ h,func,read := ⟪x ∈ A ↦ y ∈ B | ∃ W, entry_sat_l(x,W,T) ∧
    BooleanZF.bsup_sat_l(B,S,W,y)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨W,hw,xw⟩ := fn.2.2 x hx
    obtain_dep ⟨y,join⟩ := alg.sup W (sub W hw)
    exact ⟨y,W,xw,join⟩
  case unique =>
    rintro x _ y r ⟨W,xw,s⟩ ⟨U,xu,t⟩
    have eq := fn.1.2 _ _ _ xw xu
    subst U
    exact alg.order.antisymm y r s.1 t.1 (s.2.2 r t.1 t.2.1) (t.2.2 y s.1 s.2.1)
  case bound => exact fun _ _ _ ⟨_,_,h⟩ => h.1
  refine ⟨h,func,?_⟩
  intro x y xy Ω gen
  obtain_dep ⟨_,W,xw,sup⟩ := (read x y).mp xy
  apply (hit_join Z alg part gen (sub W (fn.output_mem_of_pairMember xw)) sup).trans
  refine ⟨fun h => ⟨W,xw,h⟩,?_⟩
  rintro ⟨U,xu,h⟩
  exact (fn.1.2 _ _ _ xu xw) ▸ h

theoremₛ eval_on_countable (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    Evaluate_d pairs := by
  intro A R B S z D V b F G left right part hb top f g cross
  have O := part_order Z right (U := B) (fun _ h => h) part
  obtain_dep ⟨t,T,_,graph,law⟩ := activated_graph Z O hb left f g cross
  obtain_dep ⟨h,fn,read⟩ := coefficients Z right part graph
  have gb Ω (gen : Generic_d M D V D Ω) : Ω b := by
    obtain_dep ⟨q,gq⟩ := gen.inhabited
    exact lift_hit Z right part gen gq ((part.1 b).mp hb).1 (top q (old_hit part gen gq).1)
  have eq x y (hx : M.mem x B) (hy : M.mem y B)
      (same : ∀ Ω, Generic_d M D V D Ω → (Ω x ↔ Ω y)) : x = y :=
    right.order.antisymm x y hx hy
      (reflect_order Z right part enum onto hx hy fun Ω gen => (same Ω gen).mp)
      (reflect_order Z right part enum onto hy hx fun Ω gen => (same Ω gen).mpr)
  refine ⟨h,fn,?_,?_,?_,?_⟩
  · obtain_dep ⟨i,hi,zi⟩ := fn.2.2 z left.bot_mem
    have iz := reflect_order Z right part enum onto hi right.bot_mem (fun Ω gen gi =>
      False.elim ((law Ω gen (gb Ω gen)).1 ((read z i zi Ω gen).mp gi)))
    exact (right.order.antisymm i z hi right.bot_mem iz (right.bot_le i hi)) ▸ zi
  · intro x y m i j k xi yj mk meet
    have ib := fn.output_mem_of_pairMember xi
    have jb := fn.output_mem_of_pairMember yj
    obtain_dep ⟨d,md⟩ := right.meet i j ib jb
    have kd : k = d := by
      apply eq _ _ (fn.output_mem_of_pairMember mk) md.1
      intro Ω gen
      have split := (law Ω gen (gb Ω gen)).2.1 x y m
        (fn.input_mem_of_pairMember xi) (fn.input_mem_of_pairMember yj) meet
      exact (read m k mk Ω gen).trans (split.trans
        ((and_congr (read x i xi Ω gen).symm (read y j yj Ω gen).symm).trans
          (hit_meet Z right part gen ib jb md).symm))
    exact kd.symm ▸ md
  · intro x n i j xi nj neg
    have ib := fn.output_mem_of_pairMember xi
    obtain_dep ⟨k,ik⟩ := right.imp i z ib right.bot_mem
    have jk : j = k := by
      apply eq _ _ (fn.output_mem_of_pairMember nj) ik.1
      intro Ω gen
      have flip := (law Ω gen (gb Ω gen)).2.2.1 x n (fn.input_mem_of_pairMember xi) neg
      exact (read n j nj Ω gen).trans (flip.trans ((not_congr (read x i xi Ω gen).symm).trans
        (hit_neg Z right part gen ib ik).symm))
    exact jk.symm ▸ ik
  intro x p i xp xi
  have pd := xp.elim (fun h => (f.1 x p h).2.2) (fun h => (g.1 x p h).2.2)
  exact reflect_order Z right part enum onto ((part.1 p).mp pd).1 (fn.output_mem_of_pairMember xi)
    fun Ω gen gp => (read x i xi Ω gen).mpr ((law Ω gen (gb Ω gen)).2.2.2 x p xp gp)

def evaluate : Sentence := ⟨evaluate_m,evaluate_m_freeClosed⟩

theoremₛ derives_evaluate : Derives ZFC evaluate := by
  apply Values.derive_on_countable_grounds
  intro N L enum onto η
  let I := kpair_interpretation_l N L.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l L)))
  exact (evaluate_sat_l I L.1 η).mpr (eval_on_countable L enum onto)

theoremₛ evaluate_in_model : Evaluate_d pairs := by
  have h := FirstOrderSemantics.sound_l Z derives_evaluate
  rw [Structure.satisfiesSentence_iff] at h
  obtain_dep ⟨w,_⟩ := ZF.exists_omega zf
  exact (evaluate_sat_l pairs Z.1 (Definable.nilEnv w)).mp (h (fun _ => w))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
