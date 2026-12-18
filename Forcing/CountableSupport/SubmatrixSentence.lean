import SubmatrixRealization

/-! A forcing theorem for cones on subsets of arbitrary small sets. -/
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
set_predicate RealizationLaw_d / realizationLaw_m () bound in M using I, hE, ψ :=
  ⟪∀ w ν D V b N L c a P Q T S E n l s r, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isInfiniteCardinal_iff(w,ν) →
    cond_order_sat_l(D,V,D) → ccc_sat_l(ν,D,V,D) → b ∈ D →
    (∀ p ∈ D, entry_sat_l(p,b,V)) → Formula.satisfies_cardinalLessOrEqual_iff(N,ν) →
    Pool_d(ν,b,D,N,P) → Pool_d(ν,b,D,L,Q) → Test_d(D,V,a,P,Q,T) →
    Cones.cob_sat_l(P,Q,T,S,E) → check_sat_l(b,c,a) → check_sat_l(b,N,n) →
    check_sat_l(b,L,l) → check_sat_l(b,S,s) → check_sat_l(b,E,r) →
    force_all_anchor_sat_l[⟨realCone_m ψ (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest,
      realCone_m_freeClosed ψ _ _ _ _ _ rfl rfl rfl rfl rfl⟩] (rowₛ[r,s,l,n,a],D,V,D)⟫

noncomputable def realization : Sentence :=
  ⟨realizationLaw_m ψ,realizationLaw_m_freeClosed _⟩

/-- The forcing assertion for a cone can be obtained from the
ground computation on nice names, for every binary schema. -/
theoremₛ derives_realization : Derives ZFC (realization ψ) := by
  apply Values.derive_on_countable_grounds
  intro M C enum surj η
  apply (realizationLaw_sat_l ψ (pairing C) C.1 η).mpr
  intro w ν D V b N L c a P Q T S E n l s r hw inf O cc hb top sn
    poolN poolL code cone ca cn cl cs cr p hp ne
  have Z₀ := ZFC.models_zf_l C
  have na := check_name_l M (check_range_l M Z₀) hb ca
  have nn := check_name_l M (check_range_l M Z₀) hb cn
  have nl := check_name_l M (check_range_l M Z₀) hb cl
  have ns := check_name_l M (check_range_l M Z₀) hb cs
  have nr := check_name_l M (check_range_l M Z₀) hb cr
  apply forces_countable_l O Z₀ enum surj
    (realCone_m ψ (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
    (realCone_m_freeClosed ψ _ _ _ _ _ rfl rfl rfl rfl rfl)
    (⟨Surface.sp_cons r (Surface.sp_cons s (Surface.sp_cons l (Surface.sp_cons n
      (Surface.sp_cons a Fin.elim0)))),fun _ => D⟩ : Env M 5)
    (Fin.cases nr (Fin.cases ns (Fin.cases nl (Fin.cases nn (Fin.cases na
      (fun i => Fin.elim0 i)))))) hp ne
  intro G gen gp ξ val
  have gb := gen.upward p b gp hb (top p hp)
  have ez := preserves_zfc_l O C gen
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l O Z₀ gen gb
  have en : ξ.bound 3 = e N := qval_unique_l (val 3) (chk N n cn)
  have el : ξ.bound 2 = e L := qval_unique_l (val 2) (chk L l cl)
  have es : ξ.bound 1 = e S := qval_unique_l (val 1) (chk S s cs)
  have er : ξ.bound 0 = e E := qval_unique_l (val 0) (chk E r cr)
  apply (realCone_sat_l (pairing ez) ψ ez.1 ξ (.bound 4) (.bound 3) (.bound 2)
    (.bound 1) .newest).mpr
  change RealCone_d _ ψ (ξ.bound 4) (ξ.bound 3) (ξ.bound 2) (ξ.bound 1) (ξ.bound 0)
  rw [en,el,es,er]
  exact realize C O gen e chk full inj ez gb hw inf cc sn poolN poolL code cone (val 4)

end Submatrix
end InfinitaryCombinatorics.CountableSupport
