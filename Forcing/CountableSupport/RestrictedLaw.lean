import RestrictedGeneric
import EDForcing

/-! Object ZFC certifies both factors, the dense size bounds, and their forced conclusions on the checked list. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Restricted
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
open CantorMass Stem Localization
variable {φ χ₀ : BinarySchema 1}
theoremₛ force (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {ψ₀ : BinarySchema 1} (res : Small.Solution_d pairs ψ₀ w θ P o A a Q)
    (ck : Check_d M o w k) (ct : Check_d M o S t) (hp : M.mem p P) (ne : p ≠ P)
    (τ : Formula 1 2) (closed : τ.FreeClosed)
    (pass : ∀ (K₀ : Structure.{u}), K₀.Models ZFC → ∀ e : M.Domain → K₀.Domain,
      Function.Injective e → (∀ x y, K₀.mem y (e x) ↔ ∃ v, M.mem v x ∧ e v = y) →
      ∀ G, K₀.MemberSubset G (e P) → Generic_d M P Q P (fun x => K₀.mem (e x) G) →
      ∀ ξ : Env K₀ 2, ξ.bound 1 = e w → ξ.bound 0 = e S → Formula.satisfies ξ τ) :
    Forces_d M P Q P τ (⟨Surface.sp_cons t (Surface.sp_cons k Fin.elim0),fun _ => P⟩ : Env M 2) p := by
  obtain_dep ⟨_,_,_,_,⟨pre,tp,_⟩,pr,_⟩ := res
  have O := Small.ordered Z pr pre
  have top' := Small.terminal Z pr tp
  have name {v s} (c : Check_d M o v s) := check_name_l M (check_range_l M zf) top'.1 c
  let ρ : Env M 2 := ⟨Surface.sp_cons t (Surface.sp_cons k Fin.elim0),fun _ => P⟩
  apply forces_countable_l O zf enum onto τ closed ρ
    (Fin.cases (name ct) (Fin.cases (name ck) (fun i => Fin.elim0 i))) hp ne
  intro U gen gp ξ val
  have gb := gen.upward p o gp top'.1 (top'.2 p hp)
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l O zf gen gb
  obtain_dep ⟨G,sub,filter⟩ := Eventual.filter_set Z O gen gb e chk inj full
  exact pass _ (preserves_zfc_l O Z gen) e inj full G sub filter ξ
    (qval_unique_l (val 1) (chk _ _ ck)) (qval_unique_l (val 0) (chk _ _ ct))

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Law_d / law_m () in M using I₀ :=
  ⟪∀ w μ θ S a, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isInfiniteCardinal_iff(w,μ) → μ ⊆ θ → BaireRows_d(w,μ,S) →
    Matrix.Triple_d(a,w,μ,S) → Small.Candidate_d[hechler] (w,θ,a) ∧
    Small.Candidate_d[localization] (w,θ,a) ∧
    (∀ P o A Q, Small.Solution_d[hechler] (w,θ,P,o,A,a,Q) →
      Centered.Sigma_d(w,P,Q) ∧
      (∃ C, dense_set_sat_l(P,Q,P,C) ∧ Formula.satisfies_cardinalLessOrEqual_iff(C,μ)) ∧
      ∀ k t, check_sat_l(o,w,k) → check_sat_l(o,S,t) →
      force_all_anchor_sat_l[⟨bound_m (.bound 1) .newest,
        bound_m_freeClosed _ _ rfl rfl⟩] (rowₛ[t,k],P,Q,P)) ∧
    (∀ P o A Q, Small.Solution_d[localization] (w,θ,P,o,A,a,Q) →
      (∃ C, dense_set_sat_l(P,Q,P,C) ∧ Formula.satisfies_cardinalLessOrEqual_iff(C,μ)) ∧
      ∀ k t, check_sat_l(o,w,k) → check_sat_l(o,S,t) →
      force_all_anchor_sat_l[⟨capture_m (.bound 1) .newest,
        capture_m_freeClosed _ _ rfl rfl⟩] (rowₛ[t,k],P,Q,P))⟫

noncomputable def law : Sentence := ⟨law_m,law_m_freeClosed⟩

theoremₛ derives_law : Derives ZFC law := by
  apply Values.derive_on_countable_grounds
  intro N C enum onto η
  apply (law_sat_l (pairing C) C.1 η).mpr
  intro w μ θ S a hw inf le rows tag
  refine ⟨hechler_candidate C hw inf le rows tag,loc_candidate C hw inf le rows tag,?_,?_⟩
  · intro P o A Q res
    obtain ⟨center,sz⟩ := hechler_solution C hw tag res
    refine ⟨center,sz,?_⟩
    intro k t ck ct p hp ne
    apply force C enum onto res ck ct hp ne (bound_m (.bound 1) .newest)
      (bound_m_freeClosed _ _ rfl rfl)
    intro K ez e inj full G sub gen ξ ew es
    apply (bound_sat_l (pairing ez) ez.1 ξ (.bound 1) .newest).mpr
    change Bound_d _ (ξ.bound 1) (ξ.bound 0)
    rw [ew,es]
    exact hechler_generic C ez e inj full hw inf rows tag sub gen res
  · intro P o A Q res
    refine ⟨loc_solution C tag res,?_⟩
    intro k t ck ct p hp ne
    apply force C enum onto res ck ct hp ne (capture_m (.bound 1) .newest)
      (capture_m_freeClosed _ _ rfl rfl)
    intro K ez e inj full G sub gen ξ ew es
    apply (capture_sat_l (pairing ez) ez.1 ξ (.bound 1) .newest).mpr
    change Capture_d _ (ξ.bound 1) (ξ.bound 0)
    rw [ew,es]
    exact loc_generic C ez e inj full hw inf rows tag sub gen res

end Guardrail.Restricted
end InfinitaryCombinatorics.CountableSupport
