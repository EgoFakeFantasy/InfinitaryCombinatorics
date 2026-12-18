import ConeCover
import MatrixBuild

/-! Forcing preservation of index bounds in the object language. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Cones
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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Preserves_d / preserves_m () bound in M using I :=
  ⟪∀ w ν κ θ X R D V z b A T s t, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isInfiniteCardinal_iff(w,ν) → Formula.satisfies_isOrdinal_iff(κ) →
    ν ∈ κ → Index_d(X,R,κ,θ) → cond_order_sat_l(D,V,z) →
    b ∈ D → (∀ p ∈ D, entry_sat_l(p,b,V)) → ccc_sat_l(ν,D,V,z) →
    check_sat_l(b,X,A) → check_sat_l(b,R,T) → check_sat_l(b,κ,s) → check_sat_l(b,θ,t) →
    force_all_anchor_sat_l[⟨index_m (.bound 3) (.bound 2) (.bound 1) .newest,
      index_m_freeClosed _ _ _ _ rfl rfl rfl rfl⟩] (rowₛ[t,s,T,A],D,V,z)⟫

noncomputable def preserves : Sentence := ⟨preserves_m,preserves_m_freeClosed⟩

/-- Preservation for a fixed bound ν on antichain sizes.
In the ccc case ν is the internal ω. -/
theoremₛ derives_preservation : Derives ZFC preserves := by
  apply Values.derive_on_countable_grounds
  intro N C enum onto η
  apply (preserves_sat_l (pairing C) C.1 η).mpr
  intro w ν κ θ X R D V z b A T s t hw inf k lt index O base top chain ca ct cs cu p hp ne
  have Z₀ := ZFC.models_zf_l C
  have na := check_name_l N (check_range_l N Z₀) base ca
  have nt := check_name_l N (check_range_l N Z₀) base ct
  have ns := check_name_l N (check_range_l N Z₀) base cs
  have nu := check_name_l N (check_range_l N Z₀) base cu
  apply forces_countable_l O Z₀ enum onto (index_m (.bound 3) (.bound 2) (.bound 1) .newest)
    (index_m_freeClosed _ _ _ _ rfl rfl rfl rfl)
    (⟨Surface.sp_cons t (Surface.sp_cons s (Surface.sp_cons T (Surface.sp_cons A Fin.elim0))),
      fun _ => D⟩ : Env N 4)
    (Fin.cases nu (Fin.cases ns (Fin.cases nt (Fin.cases na (fun i => Fin.elim0 i))))) hp ne
  intro G gen gp ξ val
  have gb := gen.upward p b gp base (top p hp)
  have ez := preserves_zfc_l O C gen
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l O Z₀ gen gb
  have ea : ξ.bound 3 = e X := qval_unique_l (val 3) (chk X A ca)
  have et : ξ.bound 2 = e R := qval_unique_l (val 2) (chk R T ct)
  have es : ξ.bound 1 = e κ := qval_unique_l (val 1) (chk κ s cs)
  have eu : ξ.bound 0 = e θ := qval_unique_l (val 0) (chk θ t cu)
  apply (index_sat_l (pairing ez) ez.1 ξ (.bound 3) (.bound 2) (.bound 1) .newest).mpr
  change Index_d _ (ξ.bound 3) (ξ.bound 2) (ξ.bound 1) (ξ.bound 0)
  rw [ea,et,es,eu]
  exact index_lift C O gen e inj full chk ez gb hw k inf lt chain index

end Cones
end InfinitaryCombinatorics.CountableSupport
