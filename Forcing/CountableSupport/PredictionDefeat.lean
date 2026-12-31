import PredictionRead

/-! A single internal choice of covering responses defeats a cofinal family. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Prediction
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
open Escape
local_alias "says" => Escape.Says_d M
variable (M : Structure.{u}) in
set_predicate Captures_d / captures_m (w A d L H S n y) in M :=
  ⟪Bounding.mark_sat_l(A,d,n,y) ∧
    ∀ i ∈ S, ∀ x ∈ w, Matrix.ReadDigit_d(L,H,i,n,x) → x ∈ y⟫

include Z

theoremₛ defeat (co : Often_d M κ S) (ok : ResistsAt_d M w κ A L H)
    (hd : M.mem d w) (hk : M.mem k w)
    (each : ∀ n, M.mem n w → M.mem k n → ∃ y, Captures_d M w A d L H S n y) :
    False := by
  obtainₛ J,cut := ⟪n ∈ w | k ∈ n⟫
  let ρ := ((((((Definable.nilEnv w).push w).push A).push d).push L).push H).push S
  let φ : BinarySchema 6 := {
    code := closedₛ captures_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel n y : φ.denote ρ n y ↔ Captures_d M w A d L H S n y :=
    readₛ captures_sat_l M Z.1 ((ρ.push n).push y)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨_,g,fn,pick⟩ := ZFC.collect_choice_l pairs Z φ ρ J (by
    intro n hn
    obtain_dep ⟨a,b⟩ := (cut n).mp hn
    obtain_dep ⟨y,ny⟩ := each n a b
    exact ⟨y,(rel n y).mpr ny⟩)
  have read n y (ny : ent n y g) := (rel n y).mp (pick n y ny)
  obtain_dep ⟨a,ha,tail⟩ := ok d hd k hk g (by
    intro n hn kn
    obtain_dep ⟨y,_,ny⟩ := fn.2.2 n ((cut n).mpr ⟨hn,kn⟩)
    exact ⟨y,(read n y ny).1,ny⟩)
  obtain_dep ⟨i,hi,ai⟩ := co.2 a ha
  obtain_dep ⟨n,_,_,x,hx,digit,y,ny,out⟩ := tail i (co.1 i hi) ai
  exact out ((read n y ny).2 i hi x hx digit)

theoremₛ active_set (flood : Flood_d M κ P h) :
    ∃ S, Often_d M κ S ∧ ∀ i, M.mem i S → ∃ u, M.mem u P ∧ ent i u h := by
  obtainₛ S,cut := ⟪i ∈ κ | ∃ u ∈ P, entry_sat_l(i,u,h)⟫
  refine ⟨S,⟨fun i hi => ((cut i).mp hi).1,?_⟩,fun i hi => ((cut i).mp hi).2⟩
  intro a ha
  obtain_dep ⟨i,hi,ai,u⟩ := flood a ha
  exact ⟨i,(cut i).mpr ⟨hi,u⟩,ai⟩

theoremₛ one_piece (reg : M.IsRegularCardinal pairs κ) (lt : M.mem ν κ)
    (sz : card C ν) (cover : ∀ u, M.mem u P →
      ∃ q, M.mem q P ∧ ent q u Q ∧ ∃ c, M.mem c C ∧ M.mem q c)
    (flood : Flood_d M κ P h) :
    ∃ c S, M.mem c C ∧ Often_d M κ S ∧ ∀ i, M.mem i S →
      ∃ q, M.mem q c ∧ ∃ u, M.mem u P ∧ ent i u h ∧ ent q u Q := by
  obtain_dep ⟨D,co,hit⟩ := active_set Z flood
  obtainₛ X,un := ⟪κ ∪ C⟫
  obtainₛ T,_r,edge := ⟪i, c ∈ X | ∃ q ∈ c, ∃ u ∈ P,
    entry_sat_l(i,u,h) ∧ entry_sat_l(q,u,Q)⟫ using pairs
  obtain_dep ⟨c,S,hc,cs,link⟩ := pigeonhole Z reg lt sz co (T := T) (by
    intro i hi
    obtain_dep ⟨u,hu,iu⟩ := hit i hi
    obtain_dep ⟨q,_,qu,c,hc,qc⟩ := cover u hu
    exact ⟨c,hc,(edge i c).mpr ⟨(un i).mpr (.inl (co.1 i hi)),(un c).mpr (.inr hc),
      q,qc,u,hu,iu,qu⟩⟩)
  exact ⟨c,S,hc,cs,fun i hi => ((edge i c).mp (link i hi).2).2.2⟩

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
