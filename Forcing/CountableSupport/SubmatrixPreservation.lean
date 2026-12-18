import SubmatrixEquivalence

/-! Transporting actual forced cones to regular suborders. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Submatrix
open Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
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

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
variable (ψ : BinarySchema 1)

variable (hE : Extensional M) in
set_predicate ForcesCone_d / forcesCone_m (D V a n l s r) in M using hE, ψ :=
  ⟪force_all_anchor_sat_l[⟨realCone_m ψ (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest,
    realCone_m_freeClosed ψ _ _ _ _ _ rfl rfl rfl rfl rfl⟩] (rowₛ[r,s,l,n,a],D,V,D)⟫

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate Preservation_d / preservation_m () bound in M using I, hE, ψ :=
  ⟪∀ w ν κ D V b N L c a S E n l s r, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isInfiniteCardinal_iff(w,ν) →
    cond_order_sat_l(D,V,D) → ccc_sat_l(ν,D,V,D) → b ∈ D →
    (∀ p ∈ D, entry_sat_l(p,b,V)) → Formula.satisfies_cardinalLessOrEqual_iff(N,ν) →
    Formula.satisfies_cardinalLessOrEqual_iff(L,ν) → Formula.satisfies_isOrdinal_iff(κ) →
    ν ∈ κ → preord_sat_l(S,E) → Cones.directed_sat_l(S,E,κ) →
    check_sat_l(b,c,a) → check_sat_l(b,N,n) → check_sat_l(b,L,l) →
    check_sat_l(b,S,s) → check_sat_l(b,E,r) → ForcesCone_d(D,V,a,n,l,s,r) →
    ∃ F, Rule_d(ν,F) ∧ ∀ H, Stable_d(ν,F,H) → b ∈ H →
      ∃ B R X, Trace_d(D,H,B) ∧ Trace_d(S,H,X) ∧ RegularPart_d(ν,D,V,B,R) ∧
        b ∈ B ∧ (∀ p ∈ B, entry_sat_l(p,b,R)) ∧ preord_sat_l(X,E) ∧
        ∀ t, check_sat_l(b,X,t) → ForcesCone_d(B,R,a,n,l,t,r)⟫

noncomputable def preservation : Sentence :=
  ⟨preservation_m ψ,preservation_m_freeClosed _⟩

/-- Restrict a forcing assertion to the trace of its index set.
The assertion in the conclusion quantifies over all subsets in
the smaller extension. The rule can be combined with other rules
before choosing the suborder. -/
theoremₛ derives_preservation (abs : Absolute.{0} ψ.code.erase) :
    Derives ZFC (preservation ψ) := by
  apply Values.derive_on_countable_grounds
  intro M C _ _ η
  apply (preservation_sat_l ψ (pairing C) C.1 η).mpr
  intro w ν κ D V b N L c a S E n l s r hw inf O cc hb top sn sl k lt pre dir ca cn cl cs cr force
  have cut := FirstOrderSemantics.sound_l C (derives_restriction ψ abs)
  have equiv := FirstOrderSemantics.sound_l C (derives_equivalence ψ)
  have lift := FirstOrderSemantics.sound_l C (derives_realization ψ)
  rw [Structure.satisfiesSentence_iff] at cut equiv lift
  let ρ := Definable.nilEnv w
  obtain_dep ⟨P,Q,T,p,q,code,rule⟩ :=
    (restrictionLaw_sat_l ψ (pairing C) C.1 ρ).mp (cut (fun _ => w))
      w ν D V b N L c a hw inf O cc hb sn sl ca
  have cone := ((equivalence_sat_l ψ (pairing C) C.1 ρ).mp (equiv (fun _ => w))
    w ν κ D V b N L c a P Q T S E n l s r hw inf O cc hb top sn sl k lt pre dir
    p q code ca cn cl cs cr).mpr force
  obtain_dep ⟨F,ok,part⟩ := rule S E cone
  refine ⟨F,ok,fun H stable bh => ?_⟩
  obtain_dep ⟨B,R,X,U,W,db,sx,reg,_,_,u,v,test,smallCone⟩ := part H stable bh
  have bb := (db b).mpr ⟨hb,bh⟩
  have bt p (hp : M.mem p B) := (reg.1.2 p b).mpr ⟨hp,bb,top p (reg.1.1 p hp)⟩
  have xs : M.MemberSubset X S := fun i hi => ((sx i).mp hi).1
  have ordX : Preord_d M X E := ⟨fun i hi => pre.1 i (xs i hi),
    fun i j z hi hj hz => pre.2 i j z (xs i hi) (xs j hj) (xs z hz)⟩
  refine ⟨B,R,X,db,sx,reg,bb,bt,ordX,fun t ct => ?_⟩
  exact (realizationLaw_sat_l ψ (pairing C) C.1 ρ).mp (lift (fun _ => w))
    w ν B R b N L c a U W T X E n l t r hw inf reg.2.1 reg.2.2.1 bb bt sn
    u v test smallCone ca cn cl ct cr

end Submatrix
end InfinitaryCombinatorics.CountableSupport
