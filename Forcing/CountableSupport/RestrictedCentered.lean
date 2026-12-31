import RestrictedTrim
import CenteredPieces
import NaturalDense
import HullClosure

/-! The restricted Hechler order retains the internal countable centered cover by stems. A pairwise merge stays in its own piece. -/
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
open FilterZF
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
open CantorMass Stem Localization
variable {φ χ₀ : BinarySchema 1}
variable (M : Structure.{u}) in
set_predicate Starts_d / starts_m (s p) in M := ⟪∃ F, kpair_sat_l(p,s,F)⟫

theoremₛ centered (hw : M.IsOmega w) (pos : Stem.Order_d natStemTest domTest pairs w D T t)
    (part : Slice_d M R D T B V) : Centered.Sigma_d pairs w B V := by
  have pre := (valid Z hw natStem_base pos part).1
  have O : order B V B := {refl := pre.1, trans := pre.2, zero :=
    fun p _ e => (KP.mem_irrefl_d kp B ((part.2 p B).mp e).2.1).elim }
  obtain_dep ⟨X,all,sc⟩ := ZF.fseq_countable_space_l pairs zf hw (reflexive_size Z w)
  let ρ := Definable.nilEnv w
  let test : BinarySchema 0 := {code := closedₛ starts_m (.bound 1) .newest}
  have rel s p : test.denote ρ s p ↔ Starts_d M s p :=
    readₛ starts_sat_l M Z.1 ((ρ.push s).push p) (.bound 1) .newest
  obtain_dep ⟨_,_,f,fn,law⟩ := ZF.fiber_function_l pairs zf test ρ X B
  obtainₛ F,fr := ⟪ranₛ(f)⟫
  refine ⟨F,small_range Z (hw.isOrdinal kp) sc fn.1 fn.2.1 fr,?_,?_⟩
  · intro p hp
    obtain_dep ⟨_,_,mem,_⟩ := pos
    obtain_dep ⟨_,s,H,ps,ok⟩ := (mem p).mp ((part.1 p).mp hp).1
    obtain_dep ⟨L,_,e⟩ := fn.2.2 s ((all s).mpr ((nat_read Z w s H).mp ok).1)
    exact ⟨p,hp,pre.1 p hp,L,(fr L).mpr ⟨s,e⟩,
      (((law s L).mp e).2 p).mpr ⟨hp,(rel s p).mpr ⟨H,ps⟩⟩⟩
  intro L hl
  obtain_dep ⟨s,e⟩ := (fr L).mp hl
  obtain ⟨hs,cell⟩ := (law s L).mp e
  have sub : M.MemberSubset L B := fun p hp => ((cell p).mp hp).1
  obtainₛ o,em := ⟪∅[M]⟫
  obtain_dep ⟨a,sa⟩ := (pairs).total s o
  have ha := natural_condition Z hw pos ⟨(all s).mp hs,ZF.finite_empty_l pairs zf hw em,
    fun x hx => (em x hx).elim⟩ sa
  apply Centered.piece_of_directed Z hw O sub ((cell a).mpr
    ⟨(part.1 a).mpr ⟨ha,s,o,sa,fun x hx => (em x hx).elim⟩,(rel s a).mpr ⟨o,sa⟩⟩)
  intro p hp q hq
  obtain_dep ⟨_,ps⟩ := (rel s p).mp ((cell p).mp hp).2
  obtain_dep ⟨_,qs⟩ := (rel s q).mp ((cell q).mp hq).2
  obtain_dep ⟨r,_,hr,rs,rp,rq⟩ := merge_stem Z natStem_free hw pos
    ((part.1 p).mp (sub p hp)).1 ((part.1 q).mp (sub q hq)).1 ps qs
  obtain_dep ⟨v,K,hv,vs,_,below⟩ := trim Z (natural Z w) pos part hr rs
  exact ⟨v,(cell v).mpr ⟨hv,(rel s v).mpr ⟨K,vs⟩⟩,below p (sub p hp) rp,below q (sub q hq) rq⟩

end Guardrail.Restricted
end InfinitaryCombinatorics.CountableSupport
