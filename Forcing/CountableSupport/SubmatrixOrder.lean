import SubmatrixChoice

/-! Closure operations ensuring that the intersection with a forcing is a complete suborder. -/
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
variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate RegularPart_d / regularPart_m (ν D V B R) in M using I, hE :=
  ⟪Restrict_d(D,V,B,R) ∧ cond_order_sat_l(B,R,B) ∧
    ccc_sat_l(ν,B,R,B) ∧ Complete_d(B,R,D,V)⟫

/-- One operation suffices for all future suborders of a fixed
forcing, including intersections of independently chosen hulls. -/
theoremₛ order_rule (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w ν)
    (O : order D V D) (cc : Ccc_d M pairs ν D V D) :
    ∃ F, Rule_d pairs ν F ∧ ∀ H, Stable_d pairs ν F H →
      ∀ B, Trace_d M D H B → ∃ R, RegularPart_d pairs ν D V B R := by
  obtain_dep ⟨κ,next⟩ := ZF.exists_hartogsNumber zf pairs ν
  obtain_dep ⟨G,l,meet⟩ := lower_rule Z hw inf D V
  obtainₛ P,pow := ⟪𝒫(D)⟫
  let ρ := ((Definable.nilEnv D).push D).push V
  let φ : BinarySchema 2 := {
    code := closedₛ away_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel A x : φ.denote ρ A x ↔ Away_d M D V A x :=
    readₛ away_sat_l M Z.1 ((ρ.push A).push x)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨K,r,away⟩ := selector Z hw inf P φ ρ rel
  obtain_dep ⟨F,ok,split⟩ := combine Z hw inf l r
  refine ⟨F,ok,fun H stable B tr => ?_⟩
  obtain ⟨left,right⟩ := (split H).mp stable
  have bd : M.MemberSubset B D := fun p hp => ((tr p).mp hp).1
  have cl : Closed_d pairs κ D V B := by
    refine ⟨meet H left B tr,fun A sub size bad => ?_⟩
    have ad : M.MemberSubset A D := fun x hx => bd x (sub x hx)
    obtain_dep ⟨p,hp,pd,miss⟩ := away H right A ((pow A).mpr ad)
      (fun x hx => ((tr x).mp (sub x hx)).2) ((short_iff Z next inf.1.1).mp size) bad
    exact ⟨p,(tr p).mpr ⟨pd,hp⟩,miss⟩
  obtain_dep ⟨R,rest⟩ := restrict Z bd V
  have chain' : ChainAt_d pairs κ D V :=
    fun A a => (short_iff Z next inf.1.1).mpr (cc A a)
  exact ⟨R,rest,order_of Z O rest,ccc Z cc rest cl.1,complete Z O chain' rest cl⟩

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate OrderRule_d / orderRule_m () in M using I, hE :=
  ⟪∀ w ν D V, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isInfiniteCardinal_iff(w,ν) →
    cond_order_sat_l(D,V,D) → ccc_sat_l(ν,D,V,D) →
    ∃ F, Rule_d(ν,F) ∧ ∀ H, Stable_d(ν,F,H) →
      ∀ B, Trace_d(D,H,B) → ∃ R, RegularPart_d(ν,D,V,B,R)⟫

noncomputable def orderRule : Sentence := ⟨orderRule_m,orderRule_m_freeClosed⟩

theoremₛ derives_order_rule : Derives ZFC orderRule := by
  apply Values.derive_on_countable_grounds
  intro N C _ _ η
  exact (orderRule_sat_l (pairing C) C.1 η).mpr fun _ _ _ _ => order_rule C

end Submatrix
end InfinitaryCombinatorics.CountableSupport
