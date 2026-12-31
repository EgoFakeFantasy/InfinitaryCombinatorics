import NiceTrace
import SubmatrixOrder

/-! Restrict both stocks and a fixed ground cone to the same complete subforcing. -/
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
/-- Both Tukey maps restrict simultaneously. R and E are read
only on the smaller domains. In forcing applications R is the
ground set of pairs of names forced to satisfy the chosen formula. -/
theoremₛ cone_rule (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w ν)
    (cone : Cones.COB_d pairs P Q R S E) :
    ∃ F, Rule_d pairs ν F ∧ ∀ H, Stable_d pairs ν F H →
      ∀ P' Q' X, Trace_d M P H P' → Trace_d M Q H Q' → Trace_d M S H X →
      Cones.COB_d pairs P' Q' R X E := by
  obtain_dep ⟨g,f,hg,hf,law⟩ := (Cones.cob_iff Z).mp cone
  obtain_dep ⟨A,a,left⟩ := values Z hw inf hg
  obtain_dep ⟨B,c,right⟩ := values Z hw inf hf
  obtain_dep ⟨F,r,split⟩ := combine Z hw inf a c
  refine ⟨F,r,fun H stable P' Q' X pp qq xs => ?_⟩
  obtain ⟨u,v⟩ := (split H).mp stable
  apply (Cones.cob_reduces Z).mpr
  refine ⟨g,f,⟨⟨P,S,hg⟩,?_⟩,⟨⟨S,Q,hf⟩,?_⟩,?_⟩
  · intro p hp
    obtain ⟨pP,ph⟩ := (pp p).mp hp
    obtain_dep ⟨s,hs,ps⟩ := hg.2.2 p pP
    exact ⟨s,(xs s).mpr ⟨hs,left H u p s ph ps⟩,ps⟩
  · intro i hi
    obtain ⟨si,ih⟩ := (xs i).mp hi
    obtain_dep ⟨q,hq,iq⟩ := hf.2.2 i si
    exact ⟨q,(qq q).mpr ⟨hq,right H v i q ih iq⟩,iq⟩
  exact fun p s i q hp hi => law p ((pp p).mp hp).1 i ((xs i).mp hi).1 s q

/-- The same closure rule works on the forcing, the two name
stocks and the cone. It can be enlarged to carry other witnesses. -/
theoremₛ part_rule (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w ν)
    (O : order D V D) (cc : Ccc_d M pairs ν D V D) (hb : M.mem b D)
    (sn : card N ν) (sl : card L ν) (p : Pool_d pairs ν b D N P)
    (q : Pool_d pairs ν b D L Q) (cone : Cones.COB_d pairs P Q T S E) :
    ∃ F, Rule_d pairs ν F ∧ ∀ H, Stable_d pairs ν F H →
      ∀ B X, Trace_d M D H B → Trace_d M S H X →
      ∃ R P' Q', RegularPart_d pairs ν D V B R ∧
        Trace_d M P H P' ∧ Trace_d M Q H Q' ∧
        Pool_d pairs ν b B N P' ∧ Pool_d pairs ν b B L Q' ∧ Cones.COB_d pairs P' Q' T X E := by
  obtain_dep ⟨a,ra,ord⟩ := order_rule Z hw inf O cc
  obtain_dep ⟨c,rc,left⟩ := pool_rule Z hw inf hb sn p
  obtain_dep ⟨d,rd,right⟩ := pool_rule Z hw inf hb sl q
  obtain_dep ⟨s,rs,ok⟩ := cone_rule Z hw inf cone
  obtain_dep ⟨U,ru,u⟩ := combine Z hw inf ra rc
  obtain_dep ⟨W,rw,v⟩ := combine Z hw inf rd rs
  obtain_dep ⟨F,r,split⟩ := combine Z hw inf ru rw
  refine ⟨F,r,fun H stable B X tr xs => ?_⟩
  obtain ⟨i,j⟩ := (split H).mp stable
  obtain ⟨ha,hc⟩ := (u H).mp i
  obtain ⟨hd,hs⟩ := (v H).mp j
  obtain_dep ⟨R,reg⟩ := ord H ha B tr
  obtain_dep ⟨P',pp⟩ := trace Z P H
  obtain_dep ⟨Q',qq⟩ := trace Z Q H
  exact ⟨R,P',Q',reg,pp,qq,fun t => (pp t).trans (left H hc B tr t).symm,
    fun t => (qq t).trans (right H hd B tr t).symm,ok H hs P' Q' X pp qq xs⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
