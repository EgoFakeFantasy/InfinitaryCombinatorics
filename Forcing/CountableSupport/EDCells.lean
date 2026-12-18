import EDDense

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Eventual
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
open Stem Localization
variable (hw : M.IsOmega w) (ps : Stock_d pairs w μ θ P Y)
    (ed : Ed_d M D P Q) (rows : BaireRows_d pairs w μ D)
    (gen : Generic_d M P Q P Ω)

include hw ps ed rows gen in
theoremₛ meet (hi : M.mem i w) (hj : M.mem j μ) :
    ∃ p, Ω p ∧ Demand_d M i j p := by
  let ρ := ((Definable.nilEnv w).push i).push j
  let φ : UnarySchema 2 := {
    code := closedₛ demand_m (.bound 2) (.bound 1) .newest }
  have rel p : φ.denote ρ p ↔ Demand_d M i j p :=
    readₛ demand_sat_l M Z.1 (ρ.push p) (.bound 2) (.bound 1) .newest
  suffices ∃ p, Ω p ∧ φ.denote ρ p by
    obtain_dep ⟨p,hp,h⟩ := this
    exact ⟨p,hp,(rel p).mp h⟩
  apply Mathias.meet Z gen φ ρ
  intro p hp
  obtain_dep ⟨q,hq,qp,d⟩ := extend Z hw ps ed rows hi hj hp
  exact ⟨q,hq,qp,(rel q).mpr d⟩

include ps gen in
theoremₛ has_digit (bit : Cell M Ω n y) :
    M.mem y w ∧ ∃ p, Ω p ∧ Graph_d M p n y := by
  obtain_dep ⟨p,s,F,hp,pair,ny⟩ := bit
  obtain_dep ⟨r,v,c,_,tag,⟨_,_,fn⟩,_⟩ := unpack Z ps (gen.proper p hp).1
  obtain_dep ⟨t,pt,vc⟩ := tag
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pt
  exact ⟨fn.output_mem_of_pairMember ny,p,hp,(graph_iff (show key p s v c from ⟨F,pt,vc⟩)).mpr ny⟩

include ps ed gen in
theoremₛ same_digit (bit : Cell M Ω n y) (alt : Cell M Ω n z) : y = z := by
  obtain_dep ⟨_,p,hp,py⟩ := has_digit Z ps gen bit
  obtain_dep ⟨_,q,hq,qz⟩ := has_digit Z ps gen alt
  obtain_dep ⟨r,hr,rp,rq⟩ := gen.directed p q hp hq
  obtain_dep ⟨_,_,_,_,tag,⟨_,_,fn⟩,_⟩ := unpack Z ps (gen.proper r hr).1
  exact fn.1.2 n y z
    ((graph_iff tag).mp (((ed.2 r p).mp rp).2.2.1 n y py))
    ((graph_iff tag).mp (((ed.2 r q).mp rq).2.2.1 n z qz))

include hw ps ed rows gen in
theoremₛ avoids (hj : M.mem j μ) (jg : ent j g D) :
    ∃ n, M.mem n w ∧ ∀ i, M.mem i w → M.mem n i → ∀ y, Cell M Ω i y → ¬ ent i y g := by
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨p,hp,pj,_⟩ := meet Z hw ps ed rows gen ho hj
  obtain_dep ⟨_,_,_,_,tag,⟨n,hn,fn⟩,_⟩ := unpack Z ps (gen.proper p hp).1
  refine ⟨n,hn,?_⟩
  intro i hi ni y bit
  obtain_dep ⟨_,q,hq,qy⟩ := has_digit Z ps gen bit
  obtain_dep ⟨r,_,rp,rq⟩ := gen.directed p q hp hq
  have d := ((ed.2 r q).mp rq).2.2.1 i y qy
  rcases ((ed.2 r p).mp rp).2.2.2.2 i y d with old | fresh
  · have bad := fn.input_mem_of_pairMember ((graph_iff tag).mp old)
    exact (KP.mem_irrefl_d kp i (((hw.isOrdinal kp).mem hi).transitive n ni i bad)).elim
  exact fresh j g pj jg

end Guardrail.Eventual
end InfinitaryCombinatorics.CountableSupport
