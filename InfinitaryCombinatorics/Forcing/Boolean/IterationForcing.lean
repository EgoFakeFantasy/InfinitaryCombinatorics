import InfinitaryCombinatorics.Forcing.Boolean.ConcreteIterations
import MathiasMadForced

/-! Internal witnesses for the two long iterations. The sentence demands
an actual history of successor length, properness at every row, and the
joint values forced at the last row. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

namespace Iteration

/-- Completeness uses small domains. Use a membership isomorphism to
reuse the sentence readers at their original universe, on every assignment. -/
theoremₛ lift_assignment {M : Structure.{0}} (z : M.Models ZFC) (η : Env M 0) :
    ∃ (N : Structure.{1}) (ξ : Env N 0), N.Models ZFC ∧
      ∀ s : Sentence, Formula.satisfies ξ s.formula ↔ Formula.satisfies η s.formula := by
  let N : Structure.{1} := ⟨ULift.{1} M.Domain, M.nonempty.map ULift.up,
    fun x y => M.mem x.down y.down⟩
  let down : N.Domain → M.Domain := ULift.down
  have onto : Function.Surjective down := fun x => ⟨ULift.up x,rfl⟩
  have mem : ∀ x y, N.mem x y ↔ M.mem (down x) (down y) := fun _ _ => Iff.rfl
  have nz : N.Models ZFC := by
    refine ⟨⟨?_⟩,?_⟩
    · intro x y same
      exact ULift.ext (z.1.eq_of_same_members x.down y.down fun t => same (ULift.up t))
    intro s hs
    rw [Structure.satisfiesSentence_iff]
    intro f
    apply (formula_image_l (M := N) (N := M) down onto mem s.formula _).mpr
    have eq : image_env_l (M := N) (N := M) down (⟨Fin.elim0,f⟩ : Env N 0) =
        (⟨Fin.elim0,fun i => down (f i)⟩ : Env M 0) := by
      rw [image_env_l,Env.mk.injEq]
      exact ⟨funext fun i => Fin.elim0 i,rfl⟩
    rw [eq]
    exact (Structure.satisfiesSentence_iff M s).mp (z.2 s hs) (fun i => down (f i))
  let ξ : Env N 0 := ⟨fun i => ULift.up (η.bound i),fun i => ULift.up (η.free i)⟩
  have equiv (s : Sentence) : Formula.satisfies ξ s.formula ↔ Formula.satisfies η s.formula :=
    formula_image_l (M := N) (N := M) down onto mem s.formula ξ
  exact ⟨N,ξ,nz,equiv⟩

/-- Use the common sentence language on arbitrary type-1 models
to obtain a derivation in the original object theory. -/
theoremₛ derive {s : Sentence}
    (read : ∀ {N : Structure.{1}}, N.Models ZFC → ∀ η : Env N 0, Formula.satisfies η s.formula) :
    Derives ZFC s := by
  apply FirstOrderSemantics.complete_l extensionality
  intro M z
  rw [Structure.satisfiesSentence_iff]
  intro f
  obtain_dep ⟨N,ξ,nz,equiv⟩ := lift_assignment z ⟨Fin.elim0,f⟩
  exact (equiv s).mp (read nz ξ)

theoremₛ read_small {a b c : Sentence}
    (read : ∀ {N : Structure.{1}}, N.Models ZFC → ∀ η : Env N 0,
      Formula.satisfies η a.formula →
      Formula.satisfies η b.formula ∧ Formula.satisfies η c.formula)
    {M : Structure.{0}} (z : M.Models ZFC) (η : Env M 0) (h : Formula.satisfies η a.formula) :
    Formula.satisfies η b.formula := by
  obtain_dep ⟨N,ξ,nz,equiv⟩ := lift_assignment z η
  exact (equiv b).mp (read nz ξ ((equiv a).mpr h)).1

end Iteration

section
universe u
variable {G : Structure.{u}} (I : kpair_convention_l.Interpretation G)

set_predicate ProperRows_d / properRows_m (ω F K) in G using I :=
  ⟪∀ i B R, entry_sat_l(i,B,F) → entry_sat_l(i,R,K) → proper_sat_l(ω,B,R,B)⟫

set_predicate BuildMiller_d / buildMiller_m () bound in G using I :=
  ⟪∀ ω κ γ P, groundCH_sat_l(ω,κ,γ,P) →
    ∃ δ b F K D V, Formula.satisfies_isSuccessor_iff(δ,γ) ∧
      millerHistory_sat_l(ω,b,δ,F,K) ∧ entry_sat_l(γ,D,F) ∧ entry_sat_l(γ,V,K) ∧
      row_stage_sat_l(γ,D,V,b) ∧ properRows_sat_l(ω,F,K) ∧
      force_all_anchor_sat_l[⟨millerTwo_m,millerTwo_m_freeClosed⟩] (rowₛ[],D,V,D)⟫

set_predicate BuildMathias_d / buildMathias_m () bound in G using I :=
  ⟪∀ ω κ γ P, groundCH_sat_l(ω,κ,γ,P) →
    ∃ δ b F K D V, Formula.satisfies_isSuccessor_iff(δ,γ) ∧
      mathiasHistory_sat_l(ω,b,δ,F,K) ∧ entry_sat_l(γ,D,F) ∧ entry_sat_l(γ,V,K) ∧
      row_stage_sat_l(γ,D,V,b) ∧ properRows_sat_l(ω,F,K) ∧
      force_all_anchor_sat_l[⟨mathiasTwo_m,mathiasTwo_m_freeClosed⟩] (rowₛ[],D,V,D)⟫
end

def buildMiller : Sentence := ⟨buildMiller_m,buildMiller_m_freeClosed⟩
def buildMathias : Sentence := ⟨buildMathias_m,buildMathias_m_freeClosed⟩

theoremₛ derives_buildMiller : Derives ZFC buildMiller := by
  apply derive_on_countable_grounds
  intro G z enum onto η
  apply (buildMiller_sat_l (pairing z) z.1 η).mpr
  intro ω κ γ P ground
  obtain_dep ⟨δ,b,F,K,D,V,last,it,hd,hv,proper⟩ :=
    Miller.proper_iteration z ground.1 ground.2.2.1.1
  have st := it.1.stages γ D V hd hv
  refine ⟨δ,b,F,K,D,V,last,encode_history z it,hd,hv,st,proper,?_⟩
  intro p hp nz
  apply forces_countable_l st.order (ZFC.models_zf_l z) enum onto millerTwo_m
    millerTwo_m_freeClosed _ (fun i => Fin.elim0 i) hp nz
  intro U gen _ ξ _
  obtain_dep ⟨A,fam⟩ := Mad.one_hit_of_ch z ground.1 ground.2.1 ground.2.2.2.1 ground.2.2.2.2
  exact Iteration.read_small (a := millerJoint) (b := millerTwo)
    (c := InfinitaryCombinatorics.Forcing.Boolean.millerValues)
    Iteration.miller_read (preserves_zfc_l st.order z gen) ξ
    (miller_joint_generic z ground (A := A) fam it hd hv gen ξ)

theoremₛ derives_buildMathias : Derives ZFC buildMathias := by
  apply derive_on_countable_grounds
  intro G z enum onto η
  apply (buildMathias_sat_l (pairing z) z.1 η).mpr
  intro ω κ γ P ground
  obtain_dep ⟨δ,b,F,K,D,V,last,it,hd,hv,proper⟩ :=
    Mathias.proper_iteration z ground.1 ground.2.2.1.1
  have history : MathiasHistory_d G ω b δ F K :=
    (Definable.history_iff z Mathias.formula true ω δ b F K).mpr it
  have st := it.1.stages γ D V hd hv
  refine ⟨δ,b,F,K,D,V,last,history,hd,hv,st,proper,?_⟩
  intro p hp nz
  apply forces_countable_l st.order (ZFC.models_zf_l z) enum onto mathiasTwo_m
    mathiasTwo_m_freeClosed _ (fun i => Fin.elim0 i) hp nz
  intro U gen _ ξ _
  exact Iteration.read_small (a := mathiasMad) (b := mathiasTwo) (c := mathiasValues)
    Iteration.mathias_read (preserves_zfc_l st.order z gen) ξ
    ((mathias_mad_generic z ground it hd hv gen).1 ξ)

end InfinitaryCombinatorics.Forcing.Boolean
