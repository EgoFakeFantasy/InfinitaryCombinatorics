import SubmatrixExtract
import SubmatrixSentence

/-! Ground computations and genuine forcing assertions for the same relation. -/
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

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate Equivalence_d / equivalence_m () bound in M using I, hE, ψ :=
  ⟪∀ w ν κ D V b N L c a P Q T S E n l s r, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isInfiniteCardinal_iff(w,ν) →
    cond_order_sat_l(D,V,D) → ccc_sat_l(ν,D,V,D) → b ∈ D →
    (∀ p ∈ D, entry_sat_l(p,b,V)) → Formula.satisfies_cardinalLessOrEqual_iff(N,ν) →
    Formula.satisfies_cardinalLessOrEqual_iff(L,ν) → Formula.satisfies_isOrdinal_iff(κ) →
    ν ∈ κ → preord_sat_l(S,E) → Cones.directed_sat_l(S,E,κ) →
    Pool_d(ν,b,D,N,P) → Pool_d(ν,b,D,L,Q) → Test_d(D,V,a,P,Q,T) →
    check_sat_l(b,c,a) → check_sat_l(b,N,n) →
    check_sat_l(b,L,l) → check_sat_l(b,S,s) → check_sat_l(b,E,r) →
    (Cones.cob_sat_l(P,Q,T,S,E) ↔
    force_all_anchor_sat_l[⟨realCone_m ψ (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest,
      realCone_m_freeClosed ψ _ _ _ _ _ rfl rfl rfl rfl rfl⟩] (rowₛ[r,s,l,n,a],D,V,D))⟫

noncomputable def equivalent : Sentence :=
  ⟨equivalence_m ψ,equivalence_m_freeClosed _⟩

/-- A forcing calculation on reals can be used directly as the
input of the restriction theorem. Absoluteness becomes relevant
only on passing to a suborder. -/
theoremₛ derives_equivalence : Derives ZFC (equivalent ψ) := by
  apply Values.derive_on_countable_grounds
  intro M C enum surj η
  apply (equivalence_sat_l ψ (pairing C) C.1 η).mpr
  intro w ν κ D V b N L c a P Q T S E n l s r hw inf O cc hb top sn sl k lt pre dir
    poolN poolL code ca cn cl cs cr
  constructor
  · intro cone
    have sat := FirstOrderSemantics.sound_l C (derives_realization ψ)
    rw [Structure.satisfiesSentence_iff] at sat
    exact (realizationLaw_sat_l ψ (pairing C) C.1 (Definable.nilEnv w)).mp (sat (fun _ => w))
      w ν D V b N L c a P Q T S E n l s r hw inf O cc hb top sn
      poolN poolL code cone ca cn cl cs cr
  intro force
  apply extract C enum surj O hb top hw inf cc sl k lt pre dir poolN poolL code ca
  intro H gen K e chk full inj ez
  let ρ := (⟨Surface.sp_cons r (Surface.sp_cons s (Surface.sp_cons l (Surface.sp_cons n
    (Surface.sp_cons a Fin.elim0)))),fun _ => D⟩ : Env M 5)
  let ξ := (⟨Surface.sp_cons (e E) (Surface.sp_cons (e S) (Surface.sp_cons (e L)
    (Surface.sp_cons (e N) (Surface.sp_cons (e c) Fin.elim0)))),fun _ => e D⟩ : Env K 5)
  have sat := (forcing_closed_truth_l (ZFC.models_zf_l C) O gen
    (realCone_m ψ (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
    (realCone_m_freeClosed ψ _ _ _ _ _ rfl rfl rfl rfl rfl) ρ ξ
    (Fin.cases (chk E r cr) (Fin.cases (chk S s cs) (Fin.cases (chk L l cl)
      (Fin.cases (chk N n cn) (Fin.cases (chk c a ca) (fun j => Fin.elim0 j))))))).mp
    ⟨b,at_top O hb top gen,force b hb (nz C hb)⟩
  exact (realCone_sat_l (pairing ez) ψ ez.1 ξ (.bound 4) (.bound 3) (.bound 2)
    (.bound 1) .newest).mp sat

end Submatrix
end InfinitaryCombinatorics.CountableSupport
