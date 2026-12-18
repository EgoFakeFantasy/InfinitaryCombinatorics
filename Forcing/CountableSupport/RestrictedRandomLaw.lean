import RestrictedRandomGeneric

/-! Object ZFC builds the factor and forces simultaneous avoidance for the entire prescribed stock. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Random
open Matrix Submatrix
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
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
open Prediction
open DiagramCodes InternalRelation
open CantorMass
theoremₛ order_top (res : Small.Solution_d pairs request w θ P o A a Q) :
    order P Q P ∧ Top_d (M := M) P Q o := by
  obtain_dep ⟨_,_,_,_,⟨pre,top',_⟩,pr,_⟩ := res
  exact ⟨Small.ordered Z pr pre,Small.terminal Z pr top'⟩

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Law_d / law_m () in M using I₀ :=
  ⟪∀ w E μ θ S a, Formula.satisfies_isOmega_iff(w) → RandomCode.alphabet_sat_l(w,E) →
    Formula.satisfies_isInfiniteCardinal_iff(w,μ) → μ ⊆ θ → BaireRows_d(w,μ,S) →
    Matrix.Triple_d(a,E,μ,S) → Small.Candidate_d[request] (w,θ,a) ∧
    ∀ P o A Q, Small.Solution_d[request] (w,θ,P,o,A,a,Q) →
      Prediction.Measured_d(w,P,Q) ∧
      (∃ C, dense_set_sat_l(P,Q,P,C) ∧ Formula.satisfies_cardinalLessOrEqual_iff(C,μ)) ∧
      ∀ k r t, check_sat_l(o,w,k) → check_sat_l(o,E,r) → check_sat_l(o,S,t) →
      force_all_anchor_sat_l[⟨avoidance_m (.bound 2) (.bound 1) .newest,
        avoidance_m_freeClosed _ _ _ rfl rfl rfl⟩] (rowₛ[t,r,k],P,Q,P)⟫

noncomputable def law : Sentence := ⟨law_m,law_m_freeClosed⟩

theoremₛ derives_law : Derives ZFC law := by
  apply Values.derive_on_countable_grounds
  intro N C enum onto η
  apply (law_sat_l (pairing C) C.1 η).mpr
  intro w E μ θ S a hw alpha inf le rows tag
  refine ⟨candidate C hw alpha inf le rows tag,?_⟩
  intro P o A Q res
  obtain ⟨mass,dense⟩ := solution C tag res hw
  obtain ⟨O,top'⟩ := order_top C res
  refine ⟨mass,dense,?_⟩
  intro k r t ck cr ct p hp ne
  have z := ZFC.models_zf_l C
  have name {v s} (c : Check_d N o v s) := check_name_l N (check_range_l N z) top'.1 c
  let ρ : Env N 3 := ⟨Surface.sp_cons t (Surface.sp_cons r (Surface.sp_cons k Fin.elim0)),fun _ => P⟩
  apply forces_countable_l O z enum onto (avoidance_m (.bound 2) (.bound 1) .newest)
    (avoidance_m_freeClosed _ _ _ rfl rfl rfl) ρ
    (Fin.cases (name ct) (Fin.cases (name cr) (Fin.cases (name ck) (fun i => Fin.elim0 i)))) hp ne
  intro U gen gp ξ val
  have gb := gen.upward p o gp top'.1 (top'.2 p hp)
  have ez := preserves_zfc_l O C gen
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l O z gen gb
  apply (avoidance_sat_l (pairing ez) ez.1 ξ (.bound 2) (.bound 1) .newest).mpr
  change Avoidance_d _ (ξ.bound 2) (ξ.bound 1) (ξ.bound 0)
  have ew : ξ.bound 2 = e w := qval_unique_l (val 2) (chk w k ck)
  have ee : ξ.bound 1 = e E := qval_unique_l (val 1) (chk E r cr)
  have es : ξ.bound 0 = e S := qval_unique_l (val 0) (chk S t ct)
  rw [ew,ee,es]
  exact adds C hw alpha tag res O gen gb e chk inj full ez

end Guardrail.Random
end InfinitaryCombinatorics.CountableSupport
