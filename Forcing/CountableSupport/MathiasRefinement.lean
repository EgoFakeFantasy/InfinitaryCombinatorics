import YesMetaZFC.SetTheory.CumulativeOmega
import Mathias

/-! Common refinements of all sub-stems in one Mathias fusion round. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Mathias
variable {ω top w z₀ o e N θ U Q O I z d l h g c κ A L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f t P W γ δ α : M.Domain}

section
variable (M : Structure.{u})

set_predicate Full_d / full_m (ω a) in M :=
  ⟪∀ i ∈ ω, ∃ j ∈ a, i ∈ j⟫

set_predicate Passed_d / passed_m (R i t b) in M :=
  ⟪∃ p, kpair_sat_l(p,t,b) ∧ entry_sat_l(i,p,R)⟫

set_predicate Join_d / join_m (s u t) in M :=
  ⟪∀ x, x ∈ t ↔ x ∈ s ∨ x ∈ u⟫

set_predicate Handles_d / handles_m (s R i X b) in M :=
  ⟪∀ u ∈ X, ∀ t, Join_d(s,u,t) → Passed_d(R,i,t,b)⟫

private set_predicate Refined_d / refined_m (ω s b d R i X) in M :=
  ⟪(∀ u ∈ X, u ⊆ d) → ∃ c, c ⊆ b ∧ Full_d(ω,c) ∧ Handles_d(s,R,i,X,c)⟫
end

/-- Each test can be met by shrinking the tail. Passing the test is
hereditary and licenses the next test with or without a new point.
Only the passed tests need an internal code. -/
structure Rule (I : kpair_convention_l.Interpretation M) (ω R : M.Domain)
    (E : M.Domain → M.Domain → M.Domain → Prop) : Prop where
  meet : ∀ i s b, M.mem i ω → StemPool_d I ω s b → E i s b →
    ∃ c, M.MemberSubset c b ∧ Full_d M ω c ∧ Passed_d M R i s c
  keep : ∀ i s b c, M.mem i ω → StemPool_d I ω s b → Passed_d M R i s b →
    M.MemberSubset c b → Full_d M ω c → Passed_d M R i s c
  next : ∀ i j s b t c n, M.mem i ω → M.SuccessorOf j i → StemPool_d I ω s b →
    Passed_d M R i s b → M.mem n b → M.MemberSubset s t →
    (∀ x, M.mem x t → M.mem x s ∨ x = n) →
    M.MemberSubset c b → StemPool_d I ω t c → E j t c

theoremₛ shrink (pool : StemPool_d pairs ω s b) (sub : M.MemberSubset c b)
    (big : Full_d M ω c) : StemPool_d pairs ω s c :=
  ⟨pool.1,fun x hx => pool.2.1 x (sub x hx),pool.2.2.1,big,
    fun x hx y hy => pool.2.2.2.2 x hx y (sub y hy)⟩

/-- The subsets of d are the possible choices of previously
reserved points. Meet every test on one common tail by internal
finite induction, even if the set of choices is externally infinite. -/
theoremₛ refine_all {L : M.Domain → M.Domain → M.Domain → Prop}
    (hw : M.IsOmega ω) (rule : Rule pairs ω R L) (hi : M.mem i ω)
    (full : Full_d M ω b) (power : M.IsPowerSetOf X d) (small : Finite_d pairs ω d)
    (ready : ∀ u t c, M.MemberSubset u d → Join_d M s u t →
      M.MemberSubset c b → Full_d M ω c → StemPool_d pairs ω t c ∧ L i t c) :
    ∃ c, M.MemberSubset c b ∧ Full_d M ω c ∧ Handles_d M s R i X c := by
  let η := ((((((Definable.nilEnv ω).push ω).push s).push b).push d).push R).push i
  let φ : UnarySchema 6 := {
    code := closedₛ refined_m (.bound 6) (.bound 5) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest }
  have read Y : φ.denote η Y ↔ Refined_d M ω s b d R i Y :=
    readₛ refined_sat_l M Z.1 (η.push Y) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest
  suffices done : φ.denote η X from
    (read X).mp done (fun u hu => (power u).mp hu)
  refine ZF.finite_ind_l pairs zf hw φ η ?_ ?_ X (ZF.finite_power_l zf pairs hw small power)
  · intro Y empty
    exact (read Y).mpr (fun _ => ⟨b,fun _ h => h,full,fun u hu => (empty u hu).elim⟩)
  intro Y v W _ ih ins
  apply (read W).mpr
  intro all
  obtain_dep ⟨c,cb,big,old⟩ := (read Y).mp ih
    (fun u hu => all u ((ins u).mpr (Or.inl hu)))
  obtainₛ t,un := ⟪s ∪ v⟫
  obtain_dep ⟨pool,ok⟩ := ready v t c (all v ((ins v).mpr (Or.inr rfl))) un cb big
  obtain_dep ⟨a,ac,inf,new⟩ := rule.meet i t c hi pool ok
  refine ⟨a,fun x hx => cb x (ac x hx),inf,?_⟩
  intro u hu r ur
  rcases (ins u).mp hu with prev | eq
  · exact rule.keep i r c a hi (ready u r c (all u hu) ur cb big).1 (old u prev r ur) ac inf
  subst u
  have eq := Z.1.eq_of_same_members r t (fun x => (ur x).trans (un x).symm)
  exact eq.symm ▸ new

end Mathias

end InfinitaryCombinatorics.CountableSupport
